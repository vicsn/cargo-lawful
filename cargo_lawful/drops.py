"""Verification that dropping a value has no effect that a translation without drops misses.

Aeneas translates a drop as nothing. That is right if the code that runs, the drop glue of the type,
returns on every value, and changes no memory but that of the dropped value, which nothing can read
afterwards. This module verifies both for the implementations of Drop, on a translation by Charon of
the implementations and of everything they call (translated apart from the crate under proof, whose
options may leave this code opaque).

It interprets the code on abstract values, which tell where pointers may point:

* DATA: the value holds no pointer;
* ("own", content, whole, exact, type): every pointer in the value points to memory that the destructor may
  write, of the dropped value or of its own variables, which holds content. Where whole is not None, the
  pointers point to the start of a value of this type, and may be used to reach all of its bytes. Unless
  exact, some of this memory is known to hold less than content, and must not be written. What content
  tells of a pointer or an iterator only holds when the memory is read as a value of the type;
* FOREIGN: a pointer in the value may point to other memory, which the code must not write;
* ("size", type): the size of the type;
* ("iter", id, element): a slice iterator over mutable borrows. It is only moved: a copy starts over;
* ("next", id, element, number): what the iterator id returned at one call of next.

The interpretation fails, and the drop stays unverified, on everything that it does not know to be
harmless: an assertion, an operation that may overflow, a call of a function without a body, a write
through a FOREIGN pointer, recursion, and a loop, unless each iteration takes an element from an iterator
that exists since before the loop, as a slice has finitely many elements.

It assumes that unsafe code has no undefined behavior, as every proof about compiled Rust does. The
functions of PRIMITIVES are unsafe code of the standard library, described here as documented. Every other
function is interpreted.
"""

import json

DATA = ("data",)
FOREIGN = ("foreign",)
MAX_DEPTH = 40
MAX_TYPES = 100_000
MAX_SEARCHES = 20
TYPES = {"Scalar", "Array", "Slice", "Adt", "Ref", "RawPtr", "FnDef", "FnPtr", "DynTrait", "Pattern",
         "Never", "TypeVar", "TraitType", "PtrMetadata", "Error"}
COMPARISONS = {"BitXor", "BitAnd", "BitOr", "Eq", "Lt", "Le", "Ne", "Ge", "Gt", "Cmp"}


class Unverified(Exception):
    """Why a drop is not verified."""


def one(node):
    """The variant of an enumeration that a node stands for, and its content."""
    if isinstance(node, str):
        return node, None
    if not isinstance(node, dict) or len(node) != 1 or next(iter(node.values())) is None:
        raise Unverified("its translation is unexpected")
    return next(iter(node.items()))


def own(content, whole=None, exact=True, type=None):
    return ("own", content, whole, exact, None if content in (DATA, FOREIGN) else type)


def join(a, b):
    """A value that describes both."""
    if a == b:
        return a
    if a[0] in ("size", "data") and b[0] in ("size", "data"):
        return DATA
    if a[0] == "next":
        return join(a[2], b)
    if b[0] == "next":
        return join(a, b[2])
    if a[0] == "own" and b in (DATA,) or b[0] == "own" and a in (DATA,):
        # The parts of one value: those that hold pointers decide.
        return a if a[0] == "own" else b
    if a[0] == "own" and b[0] == "own":
        return own(join(a[1], b[1]), a[2] if a[2] == b[2] else None, a[1] == b[1] and a[3] and b[3],
                   a[4] if a[4] == b[4] else None)
    return FOREIGN


def covers(memory, value):
    """Whether what memory tells of some memory still holds after a write of value. That an iterator
    advances only when it returns an element does not survive any write."""
    if memory[0] in ("own", "data") and value[0] in ("data", "size"):
        return True
    return memory == FOREIGN or memory[0] in ("own", "data") and join(memory, value) == memory


class Crate:
    """The translation of a crate, as Charon serializes it."""

    def __init__(self, crate):
        self.funs = {f["def_id"]: f for f in crate["fun_decls"] if f}
        self.types = {t["def_id"]: t for t in crate["type_decls"] if t}
        self.impls = {i["def_id"]: i for i in crate["trait_impls"] if i}
        self.traits = {t["def_id"]: t for t in crate["trait_decls"] if t}
        self.globals = {g["def_id"]: g for g in crate["global_decls"] if g}
        self.drops = self.paths = None
        # The number of a crate tells it from those of the same name. A crate may be named like one of the
        # standard library: nothing is then taken for a part of it.
        names = [i["item_meta"]["name"] for items in (self.funs, self.types) for i in items.values()]
        self.standard = not any(n[0]["Ident"][0] in ("core", "alloc", "std") and n[0]["Ident"][1]
                                for n in names if n and "Ident" in n[0])
        # Charon interns types, trait references, constants and spans apart, each from the number 0.
        self.interned = {"type": {}, "trait": {}, "constant": {}}
        nodes = [crate]
        while nodes:
            node = nodes.pop()
            if isinstance(node, list):
                nodes.extend(node)
            elif isinstance(node, dict):
                pair = node.get("Value")
                if len(node) == 1 and isinstance(pair, list) and len(pair) == 2 \
                        and isinstance(pair[0], int) and (kind := self.kind(pair[1])):
                    self.interned[kind][pair[0]] = pair[1]
                nodes.extend(node.values())

    @staticmethod
    def kind(value):
        if value == "Never":
            return "type"
        if isinstance(value, dict):
            if "trait_decl_ref" in value:
                return "trait"
            if len(value) == 1 and next(iter(value)) in TYPES:
                return "type"
        if isinstance(value, list) and len(value) == 2 and Crate.is_type(value[1]):
            return "constant"
        return None

    @staticmethod
    def is_type(node):
        return isinstance(node, dict) and (set(node) == {"Deduplicated"} or (
            set(node) == {"Value"} and Crate.kind(node["Value"][1]) == "type"))

    def get(self, node, kind):
        if isinstance(node, dict) and set(node) == {"Deduplicated"}:
            return self.interned[kind][node["Deduplicated"]]
        if isinstance(node, dict) and set(node) == {"Value"}:
            return node["Value"][1]
        return node

    def type_path(self, number):
        """The path of a type, or None if it is not enough to name it."""
        name = self.types[number]["item_meta"]["name"]
        if any("Ident" not in e or e["Ident"][1] for e in name):
            return None
        path = self.path(name)
        if self.paths is None:
            self.paths = [self.path(t["item_meta"]["name"]) for t in self.types.values()]
        return path if self.paths.count(path) == 1 else None

    def path(self, name):
        """A name, with {} for each implementation."""
        return "::".join(e["Ident"][0] if "Ident" in e else "{}" for e in name)

    def drop_impls(self):
        """The implementations of Drop for the types, by type."""
        if self.drops is not None:
            return self.drops
        self.drops = found = {}
        for impl in self.impls.values():
            trait = self.traits.get(impl["impl_trait"]["id"])
            if trait and trait["item_meta"]["lang_item"] == "Drop":
                ty = self.get(impl["impl_trait"]["generics"]["types"][0], "type")
                if "Adt" in ty and not ty["Adt"]["builtin"]:
                    found[ty["Adt"]["id"]] = impl
        return found


class Env:
    """What the generic parameters of an item stand for: those of the item, and those of a method where
    an implementation binds them."""

    def __init__(self, types=(), constants=(), traits=(), method=None):
        self.types, self.constants, self.traits, self.method = types, constants, traits, method

    def find(self, kind, var, depth):
        if "Free" in var:
            values, index = getattr(self, kind), var["Free"]
        else:
            level, index = var["Bound"]
            if level != depth or self.method is None:
                raise Unverified("it uses a type under a binder")
            values = getattr(self.method, kind)
        if index >= len(values):
            raise Unverified("it uses an unknown generic parameter")
        return values[index]


class Destructors(Crate):
    """The interpretation of destructors."""

    def __init__(self, crate):
        super().__init__(crate)
        self.count = 0
        self.dropped = set()  # the parameters of the implementation whose values it drops
        self.unimplemented = set()  # the types that it drops for which the crate has no implementation of Drop

    # Types and trait references, in terms of the parameters of the implementation under verification.

    def ty(self, node, env, depth=0):
        kind, x = one(self.get(node, "type"))
        if kind == "Never":
            return ("never",)
        if kind == "Scalar":
            return ("scalar", json.dumps(x))
        if kind == "TypeVar":
            return env.find("types", x, depth)
        if kind == "Adt":
            generics = x["generics"]
            return ("adt", x["id"], tuple(self.ty(t, env, depth) for t in generics["types"]),
                    tuple(self.constant(c, env, depth) for c in generics["const_generics"]),
                    json.dumps(x["builtin"]) if x["builtin"] not in (None, "Tuple") else x["builtin"],
                    *([True] if generics["regions"] else []))
        if kind == "Array":
            return ("array", self.ty(x[0], env, depth), self.constant(x[1], env, depth))
        if kind == "Slice":
            return ("slice", self.ty(x[0], env, depth))
        if kind in ("Ref", "RawPtr"):
            return ("pointer", self.ty(x[1] if kind == "Ref" else x[0], env, depth), x[-1])
        # Two of these are never known to be the same type.
        self.count += 1
        return ("other", kind, self.count)

    def constant(self, node, env, depth):
        kind = self.get(node, "constant")[0]
        if isinstance(kind, dict) and "Var" in kind:
            return env.find("constants", kind["Var"], depth)
        if isinstance(kind, dict) and ("Integer" in kind or "Bool" in kind):
            return json.dumps(kind)
        self.count += 1
        return self.count

    def generics(self, node, env, depth=0):
        return Env(tuple(self.ty(t, env, depth) for t in node["types"]),
                   tuple(self.constant(c, env, depth) for c in node["const_generics"]),
                   tuple(self.trait(t["skip_binder"], env, depth + 1) for t in node["trait_refs"]))

    def trait(self, node, env, depth=0):
        """("impl", its number, what its parameters stand for), or None if the implementation is not
        known."""
        kind = self.get(node, "trait")["kind"]
        if not isinstance(kind, dict):
            return None
        if "TraitImpl" in kind:
            return ("impl", kind["TraitImpl"]["id"], self.generics(kind["TraitImpl"]["generics"], env, depth))
        if "Clause" in kind:
            return env.find("traits", kind["Clause"][0], depth)
        if "ParentClause" in kind:
            parent = self.trait(kind["ParentClause"][0], env, depth)
            if parent:
                refs = self.impls[parent[1]]["implied_trait_refs"]
                return self.trait(refs[kind["ParentClause"][1]]["skip_binder"], parent[2], 1)
        return None

    def function(self, pointer, env):
        """The function that a call runs, and what its parameters stand for."""
        generics = self.generics(pointer["generics"], env)
        kind, x = one(pointer["kind"])
        if kind == "Fun":
            return x, generics
        if kind != "Trait":
            raise Unverified("its translation is unexpected")
        node, method = x
        found = self.trait(node, env)
        if not found:
            raise Unverified("it calls a method of a trait whose implementation depends on the type")
        methods = self.impls[found[1]]["methods"]
        if method >= len(methods) or not methods[method]:
            raise Unverified("it calls a provided method of a trait")
        target = methods[method]["skip_binder"]
        inner = Env(found[2].types, found[2].constants, found[2].traits, generics)
        return target["id"], self.generics(target["generics"], inner)

    def holds_pointer(self, ty, seen=()):
        """Whether a value of this type may hold a pointer. A union may hold the bytes of one."""
        if ty[0] in ("scalar", "never"):
            return False
        if ty[0] in ("array", "slice"):
            return self.holds_pointer(ty[1], seen)
        if ty[0] != "adt" or ty in seen or len(seen) > MAX_DEPTH:
            return True
        if ty[4] == "Tuple":
            return any(self.holds_pointer(t, seen) for t in ty[2])
        decl = self.types.get(ty[1])
        kind = decl and decl["kind"]
        if ty[4] or not isinstance(kind, dict) or not {"Struct", "Enum"} & set(kind):
            return True
        return any(self.holds_pointer(f, (*seen, ty)) for f in self.fields(decl, ty))

    def fields(self, decl, ty):
        kind, x = one(decl["kind"])
        fields = [f for v in x for f in v["fields"]] if kind == "Enum" else x
        traits = tuple(None for _ in decl["generics"]["trait_clauses"])
        return [self.ty(f["ty"], Env(ty[2], ty[3], traits)) for f in fields]

    def memory(self, ty):
        """What memory that holds a value of this type, which comes from elsewhere, holds."""
        return FOREIGN if self.holds_pointer(ty) else DATA

    def whole(self, ty):
        """The type, without MaybeUninit, which does not change the size."""
        while self.standard and ty[0] == "adt" and ty[1] in self.types \
                and self.path(self.types[ty[1]]["item_meta"]["name"]) == "core::mem::maybe_uninit::MaybeUninit":
            ty = ty[2][0]
        return ty

    # Places, operands and values. A state maps the variables to their values.

    def read(self, place, state, env):
        value = self.read_place(place, state, env)
        if value[0] in ("own", "foreign") and not self.holds_pointer(self.ty(place["ty"], env)):
            return DATA
        return value

    def read_place(self, place, state, env):
        """What the place holds. Unlike read, this does not use its type: a union may hold a pointer
        where a field has none, and a borrow of the field reaches it."""
        kind, x = one(place["kind"])
        if kind == "Local":
            value = state["locals"].get(x)
            if value is None:
                raise Unverified("it reads a variable that may not be set")
            return value
        if kind == "Global":
            return FOREIGN
        base, elem = self.projection(kind, x)
        value = self.read_place(base, state, env)
        if elem == "PtrMetadata":
            return DATA
        if elem == "Deref":
            return self.pointee(value, place, env) if value[0] == "own" else FOREIGN
        if elem == "Field":
            return value[2] if value[0] == "next" else value if value[0] in ("own", "data") else FOREIGN
        if elem in ("Index", "Subslice"):
            raise Unverified("it indexes, which may panic")
        raise Unverified("it computes an address")

    def pointee(self, pointer, place, env):
        """The content of the memory that a pointer points to, which a place is."""
        if pointer[1] not in (DATA, FOREIGN) and pointer[4] != self.ty(place["ty"], env):
            raise Unverified("it changes the type of a pointer to a pointer or an iterator")
        return pointer[1]

    @staticmethod
    def projection(kind, x):
        if kind != "Projection":
            raise Unverified("its translation is unexpected")
        return x[0], one(x[1])[0]

    def write(self, place, value, state, env):
        kind, x = one(place["kind"])
        if kind == "Local":
            local = x
            if local in state["borrowed"]:
                if local not in state["locals"] or not covers(state["locals"][local], value):
                    raise Unverified("it changes a variable that is borrowed")
            else:
                state["locals"][local] = value
            return
        if kind == "Global":
            raise Unverified("it writes a static")
        base, elem = self.projection(kind, x)
        if elem == "Deref":
            pointer = self.read(base, state, env)
            if pointer[0] != "own":
                raise Unverified("it may write memory that is not that of the value")
            if not pointer[3]:
                raise Unverified("it writes one of several variables")
            if not covers(self.pointee(pointer, place, env), value):
                raise Unverified("it stores a pointer, or changes an iterator")
            return
        if elem != "Field":
            raise Unverified("it writes to an address that it computes")
        # The other fields keep their values.
        if "Local" in base["kind"] and base["kind"]["Local"] not in state["locals"]:
            return self.write(base, value, state, env)
        self.write(base, join(self.read_place(base, state, env), value), state, env)

    def borrow(self, place, state, env):
        """A pointer to a place."""
        content = self.read_place(place, state, env)
        ty = self.ty(place["ty"], env)
        whole = self.whole(ty)
        base, direct = place, True
        while True:
            kind, x = one(base["kind"])
            if kind == "Global":
                return FOREIGN
            if kind == "Local":
                state["borrowed"].add(x)
                return own(content, whole, True, ty)
            base, elem = self.projection(kind, x)
            if elem == "Deref":
                pointer = self.read_place(base, state, env)
                if pointer[0] != "own":
                    return FOREIGN
                # A borrow of what a pointer points to reaches at most as far as the pointer.
                return own(content, whole if not direct or pointer[2] == whole else None, pointer[3], ty)
            if self.read_place(base, state, env)[0] not in ("own", "data", "foreign"):
                # A write to a part of an iterator changes what is known of all of it.
                return FOREIGN
            direct = False

    def operand(self, operand, state, env):
        kind, x = one(operand)
        if kind in ("Copy", "Move"):
            value = self.read(x, state, env)
            return FOREIGN if value[0] == "iter" and kind == "Copy" else value
        if kind != "Const":
            raise Unverified("its translation is unexpected")
        ty = self.ty(self.get(x, "constant")[1], env)
        return self.memory(ty)

    def rvalue(self, rvalue, ty, state, env):
        kind, x = one(rvalue)
        if kind == "Use":
            return self.operand(x[0], state, env)
        if kind in ("Ref", "RawPtr"):
            return self.borrow(x["place"], state, env)
        if kind == "Aggregate":
            value = DATA
            for operand in x[1]:
                value = join(value, self.operand(operand, state, env))
            form, adt = one(x[0])
            if form == "Adt" and adt[2] is not None:
                # The other fields of a union read this one as another type.
                return DATA if value == DATA else FOREIGN
            return value
        if kind == "Repeat":
            return self.operand(x["operand"], state, env)
        if kind in ("Discriminant", "NullaryOp"):
            return DATA
        if kind == "BinaryOp":
            operator, overflow = one(x[0])
            if operator in ("Add", "Sub", "Mul", "Shl", "Shr") and overflow == "Wrap":
                return DATA
            if operator not in COMPARISONS or overflow is not None:
                raise Unverified("it computes a number, which may overflow")
            return DATA
        if kind == "UnaryOp":
            if x[0] == "Not":
                return DATA
            operator, cast = one(x[0])
            if operator != "Cast":
                raise Unverified("it computes a number, which may overflow")
            value = self.operand(x[1], state, env)
            if not self.holds_pointer(ty):
                return DATA
            form = one(cast)[0]
            if form == "Unsize" and value[0] == "own" and ty[0] == "pointer" and ty[1][0] == "slice" \
                    and value[4] and value[4][:2] == ("array", ty[1][1]):
                return own(value[1], None, value[3], ty[1])
            return value if form in ("RawPtr", "Unsize", "Subtype") else FOREIGN
        raise Unverified(f"it uses {kind}")

    # Statements. Running a block gives the states in which it ends, by how: "next" for its end,
    # "return", and ("break", n) or ("continue", n) for a loop around it.

    def merge(self, a, b):
        if a is None or b is None:
            return a or b
        # A pointer may still tell what a borrowed variable held.
        for local in a["borrowed"] | b["borrowed"]:
            if local in a["locals"] and local in b["locals"] and a["locals"][local] != b["locals"][local]:
                raise Unverified("a variable that is borrowed holds one of several values")
        return dict(
            locals={k: join(v, b["locals"][k]) for k, v in a["locals"].items() if k in b["locals"]},
            borrowed=a["borrowed"] | b["borrowed"], advanced=a["advanced"] & b["advanced"])

    def copy(self, state):
        return dict(locals=dict(state["locals"]), borrowed=set(state["borrowed"]),
                    advanced=set(state["advanced"]))

    def block(self, block, state, env, depth):
        ends = {}
        for statement in block["statements"]:
            name, x = one(statement["kind"])
            if (x is None) != (name in ("Nop", "Return", "UnwindTerminate", "UnwindResume", "UndefinedBehavior")):
                raise Unverified("its translation is unexpected")
            if name in ("Switch", "Loop"):
                inner = (self.switch if name == "Switch" else self.loop)(x, state, env, depth)
                state = inner.pop("next", None)
                for end, found in inner.items():
                    ends[end] = self.merge(ends.get(end), found)
                if state is None:
                    return ends
            elif name == "Return" or name in ("Break", "Continue"):
                end = "return" if name == "Return" else (name.lower(), x)
                ends[end] = self.merge(ends.get(end), state)
                return ends
            else:
                self.statement(name, x, state, env, depth)
        ends["next"] = self.merge(ends.get("next"), state)
        return ends

    def statement(self, name, x, state, env, depth):
        if name in ("Nop", "PlaceMention", "Borrowck"):
            return
        if name in ("StorageLive", "StorageDead"):
            state["locals"].pop(x, None)
            state["borrowed"].discard(x)
        elif name == "Assign":
            self.write(x[0], self.rvalue(x[1], self.ty(x[0]["ty"], env), state, env), state, env)
        elif name == "Call":
            called, pointer = one(x["call"]["func"])
            if called != "Regular":
                raise Unverified("it calls a function pointer")
            args = [self.operand(a, state, env) for a in x["call"]["args"]]
            target, generics = self.function(pointer, env)
            self.write(x["dest"], self.call(target, generics, args, depth), state, env)
        elif name == "Drop":
            self.drop(self.ty(x["place"]["ty"], env), lambda: self.borrow(x["place"], state, env), depth)
        else:
            raise Unverified("it may panic" if name in ("Assert", "Panic") else f"it uses {name}")

    def switch(self, x, state, env, depth):
        labels = x["data"]["branches"]
        kind, scrutinee = one(x["data"]["scrutinee"])
        value = None
        if kind == "Discriminant":
            value = self.read(scrutinee, state, env)
        ends = {}
        for index, branch in enumerate(x["branches"]):
            inner = self.copy(state)
            if value and value[0] == "next":
                # The iterator returned an element where another branch takes None, the variant 0.
                others = [self.get(label, "constant")[0] for label, target in labels if target != index]
                if any(isinstance(c, dict) and "Discriminant" in c and c["Discriminant"][1] == 0 for c in others):
                    inner["advanced"].add((value[1], value[3]))
            for end, found in self.block(branch, inner, env, depth).items():
                ends[end] = self.merge(ends.get(end), found)
        return ends

    def loop(self, body, state, env, depth):
        head = self.copy(state)
        for _ in range(10):
            start = self.copy(head)
            start["advanced"] = set()
            known, before = {v[1] for v in self.iterators(head)}, self.count
            ends = self.block(body, start, env, depth)
            if "next" in ends:
                raise Unverified("it has a loop without an end")
            again = ends.pop(("continue", 0), None)
            if again is None:
                break
            merged = self.merge(self.copy(head), again)
            merged["advanced"] = head["advanced"]
            if merged["locals"] == head["locals"] and merged["borrowed"] == head["borrowed"]:
                # Each iteration takes an element itself, from an iterator that the loop found.
                if not any(id in known and number > before for id, number in again["advanced"]):
                    raise Unverified("it has a loop that may not end")
                break
            head = merged
        else:
            raise Unverified("it has a loop that changes its variables in too many ways")
        found = {}
        for end, inner in ends.items():
            inner["advanced"] = head["advanced"]
            if isinstance(end, tuple):
                end = "next" if end == ("break", 0) else (end[0], end[1] - 1)
            found[end] = self.merge(found.get(end), inner)
        return found

    def iterators(self, state):
        nodes = list(state["locals"].values())
        while nodes:
            value = nodes.pop()
            if value[0] == "iter":
                yield value
            elif value[0] == "own":
                nodes.append(value[1])

    # Functions.

    def call(self, target, env, args, depth):
        decl = self.funs.get(target)
        if not decl:
            raise Unverified("it calls an unknown function")
        name = self.path(decl["item_meta"]["name"])
        if not decl["item_meta"]["is_local"] and (primitive := self.primitive(decl, name)):
            return primitive(self, env, args, depth)
        kind, body = one(decl["body"])
        if kind != "Structured":
            raise Unverified(f"it calls {name}, whose code is not translated")
        if depth == MAX_DEPTH:
            raise Unverified("it nests too many calls")
        locals_ = {i + 1: value for i, value in enumerate(args)}
        if body["locals"]["arg_count"] != len(args):
            raise Unverified(f"it calls {name}, which takes a tuple of arguments")
        state = dict(locals=locals_, borrowed=set(), advanced=set())
        try:
            ends = self.block(body["body"], state, env, depth + 1)
        except Unverified as error:
            raise Unverified(f"{error}, in {name}" if ", in " not in str(error) else str(error)) from None
        if set(ends) != {"return"}:
            raise Unverified(f"{name} may not return")
        return ends["return"]["locals"].get(0, DATA)

    def primitive(self, decl, name):
        if not self.standard:
            return None
        found = PRIMITIVES.get(name)
        if name == "core::slice::iter::{}::next":
            impl = decl["item_meta"]["name"][-2]["Impl"]
            ty = self.get(self.impls[impl["Trait"]]["impl_trait"]["generics"]["types"][0], "type") \
                if "Trait" in impl else {}
            id = ty["Adt"]["id"] if isinstance(ty, dict) and "Adt" in ty else None
            if id not in self.types or \
                    self.path(self.types[id]["item_meta"]["name"]) != "core::slice::iter::IterMut":
                return None
        return found

    def drop(self, ty, pointer, depth):
        """The drop of a value of this type, that pointer() points to."""
        if ty[0] in ("scalar", "never", "pointer"):
            return
        if ty[0] == "param":
            # Whether this drop has effects depends on the use of the type. It may write any pointer to
            # the value.
            if pointer() not in (own(FOREIGN), own(FOREIGN, ty)):
                raise Unverified("it drops a value that is not its own, or not known to be of this type")
            self.dropped.add(ty[1])
            return
        if ty[0] in ("array", "slice"):
            return self.drop(ty[1], pointer, depth)
        if ty[0] != "adt" or ty[1] not in self.types and ty[4] != "Tuple":
            raise Unverified("it drops a value of an unknown type")
        if depth >= MAX_DEPTH:
            raise Unverified("it nests too many drops")
        if ty[4] == "Tuple":
            for field in ty[2]:
                self.drop(field, pointer, depth + 1)
            return
        decl = self.types[ty[1]]
        impl = self.drop_impls().get(ty[1])
        if ty[4] or not isinstance(decl["kind"], dict) or not {"Struct", "Enum", "Union"} & set(decl["kind"]):
            raise Unverified("it drops a value of an unknown type")
        if not impl:
            path = self.type_path(ty[1])
            if path is None:
                raise Unverified("it drops a value of a type that its path does not tell")
            self.unimplemented.add(path)
        if impl:
            target = next(m for m in impl["methods"] if m)["skip_binder"]["id"]
            parameters = [self.get(t, "type") for t in
                          self.get(impl["impl_trait"]["generics"]["types"][0], "type")["Adt"]["generics"]["types"]]
            if parameters != [{"TypeVar": {"Free": i}} for i in range(len(parameters))]:
                raise Unverified("it drops a value whose implementation of Drop orders its parameters")
            traits = tuple(None for _ in impl["generics"]["trait_clauses"])
            self.call(target, Env(ty[2], ty[3], traits), [pointer()], depth + 1)
        if "Union" in decl["kind"] or decl["item_meta"]["lang_item"] == "ManuallyDrop":
            return
        for field in self.fields(decl, ty):
            self.drop(field, pointer, depth + 1)

    def verify(self, impl, searched):
        """Verify the method drop of an implementation of Drop. Returns the numbers of the parameters
        of its type whose values it drops: the drop has no effect if theirs has none. A crate lacks the
        implementations that no item names: searched are the paths of the types for which it has them."""
        try:
            self.unimplemented = set()
            found = self.interpret(impl)
            if self.unimplemented - searched:
                raise Unverified("it drops values whose implementation of Drop is not translated")
            return found
        except (KeyError, IndexError, TypeError, ValueError, AttributeError, StopIteration,
                RecursionError) as error:
            raise Unverified(f"its translation is unexpected ({type(error).__name__}: {error})") from error

    def interpret(self, impl):
        self.dropped = set()
        generics = impl["generics"]
        env = Env(tuple(("param", t["index"]) for t in generics["types"]),
                  tuple(("param", c["index"]) for c in generics["const_generics"]),
                  tuple(None for _ in generics["trait_clauses"]))
        ty = self.ty(impl["impl_trait"]["generics"]["types"][0], env)
        if ty[2] != env.types:
            raise Unverified("the implementation is for some instances of the type")
        target = next(m for m in impl["methods"] if m)["skip_binder"]["id"]
        self.call(target, env, [own(self.memory(ty), self.whole(ty))], 0)
        return self.dropped


# The unsafe code of the standard library that the interpretation does not enter.

def size_of(self, env, args, depth):
    return ("size", self.whole(env.types[0]))


def from_raw_parts_mut(self, env, args, depth):
    """The bytes of the whole value that the pointer points to."""
    pointer, size = args
    unit = self.whole(env.types[0])
    if pointer[0] != "own" or size[0] != "size" or pointer[2] != size[1] \
            or unit not in [("scalar", json.dumps({"Integer": {"Unsigned": "U8"}})),
                            ("scalar", json.dumps({"Integer": {"Signed": "I8"}}))]:
        raise Unverified("it makes a slice that is not known to be the bytes of a value")
    return own(pointer[1], None, pointer[3])


def iter_mut(self, env, args, depth):
    self.count += 1
    return ("iter", self.count, own(args[0][1], None, args[0][3], env.types[0]) if args[0][0] == "own" else FOREIGN)


def next_mut(self, env, args, depth):
    if args[0][0] != "own" or args[0][1][0] != "iter":
        raise Unverified("it uses an unknown iterator")
    _, number, element = args[0][1]
    self.count += 1
    return ("next", number, element, self.count)


def uninitialized(self, env, args, depth):
    return DATA


def drop_in_place(self, env, args, depth):
    self.drop(env.types[0], lambda: args[0], depth)
    return DATA


PRIMITIVES = {
    "core::mem::size_of": size_of,
    "core::slice::raw::from_raw_parts_mut": from_raw_parts_mut,
    "core::slice::{}::iter_mut": iter_mut,
    "core::slice::iter::{}::next": next_mut,
    "core::mem::maybe_uninit::{}::zeroed": uninitialized,
    "core::mem::maybe_uninit::{}::uninit": uninitialized,
    "core::ptr::drop_in_place": drop_in_place,
    "core::ptr::mut_ptr::{}::drop_in_place": drop_in_place,
}


def verdicts(translate, implemented, others):
    """Verify the implementations of Drop of the types implemented, by path. Returns what verify returns,
    or why the drop is not verified, for each type that has an implementation among these, others and the
    types whose drops they run. translate returns the translation of a crate by Charon with the bodies of
    everything, from where the options start it, or None if one of them finds nothing."""
    searched = {*implemented, *others}
    for _ in range(MAX_SEARCHES):
        # Charon fails if it does not find a type by its path. Without generic arguments, a type stands for
        # every instance.
        crate = translate([f"--start-from={path}" for path in sorted(searched)]
                          + [f"--start-from-if-exists={{impl core::ops::drop::Drop for {path}}}"
                             for path in sorted(searched)])
        if crate is None:
            break
        code, found, missing = Destructors(crate), {}, set()
        for number, impl in code.drop_impls().items():
            path = code.type_path(number)
            try:
                if path is None:
                    path = code.path(code.types[number]["item_meta"]["name"])
                    raise Unverified("its path does not tell it")
                found[path] = code.verify(impl, searched)
            except Unverified as reason:
                found[path] = reason
                missing |= code.unimplemented - searched
        if not missing:
            return found
        searched |= missing
    return dict.fromkeys(searched, Unverified("Charon does not find all the types whose drops it runs"))


class Anything(Env):
    """Where any type may stand for the generic parameters."""

    def find(self, kind, var, depth):
        return None if kind == "traits" else ("param", json.dumps(var))


class Instances:
    """What stands for the type parameters of the items of a crate, wherever the crate uses them."""

    # Where a node of the translation is a type, a trait reference or a constant. Elsewhere, an interned
    # node is taken for any of them.
    HINTS = {"ty": "type", "types": "type", "inputs": "type", "output": "type", "Ref": "type", "RawPtr": "type",
             "SizeOf": "type", "AlignOf": "type", "TypeId": "type", "const_generics": "constant",
             "Const": "constant", "trait_refs": "trait", "parent_trait_refs": "trait",
             "implied_trait_refs": "trait", "ParentClause": "trait", "Trait": "trait"}

    def __init__(self, crate):
        self.crate = crate
        self.items = {}  # by kind and number: its types, and the items that it uses with their arguments
        for kind, decls in ("fun", crate.funs), ("impl", crate.impls), ("trait", crate.traits), ("global", crate.globals):
            for number, decl in decls.items():
                self.types, self.used = set(), set()
                self.walk({k: v for k, v in decl.items() if k not in ("item_meta", "src")})
                self.items[kind, number] = self.types, self.used
        # The implementations of each method of a trait.
        self.methods = {}
        for number, impl in crate.impls.items():
            for index, method in enumerate(impl["methods"]):
                if method:
                    self.methods.setdefault((impl["impl_trait"]["id"], index), []).append(
                        (("impl", number), method["skip_binder"]["id"], self.arguments(method["skip_binder"]["generics"])))
        for number, trait in crate.traits.items():
            for index, method in enumerate(trait["methods"]):
                if method and (default := method["skip_binder"].get("default")):
                    self.methods.setdefault((number, index), []).append(
                        (("trait", number), default["id"], self.arguments(default["generics"])))
        # What each implementation gives to its trait.
        self.given = {number: (impl["impl_trait"]["id"], self.arguments(impl["impl_trait"]["generics"]))
                      for number, impl in crate.impls.items()}

    def arguments(self, generics):
        return tuple(self.crate.ty(t, Anything()) for t in generics["types"])

    def walk(self, root):
        seen, todo = set(), [(root, None)]
        while todo:
            node, hint = todo.pop()
            if isinstance(node, list):
                todo.extend((child, hint) for child in node)
                continue
            if not isinstance(node, dict):
                continue
            if set(node) == {"Deduplicated"}:
                number = node["Deduplicated"]
                kinds = [hint] if hint and number in self.crate.interned[hint] else self.crate.interned
                found = [(k, self.crate.interned[k][number]) for k in kinds if number in self.crate.interned[k]]
            elif set(node) == {"Value"} and isinstance(node["Value"], list) and (
                    kind := Crate.kind(node["Value"][1])):
                number, value = node["Value"]
                found = [(kind, value)]
            else:
                kind, generics = node.get("kind"), node.get("generics")
                if isinstance(kind, dict) and generics and "Fun" in kind:
                    self.used.add((("fun", kind["Fun"]), self.arguments(generics)))
                if isinstance(kind, dict) and generics and "Trait" in kind:
                    reference = self.crate.get(kind["Trait"][0], "trait")["trait_decl_ref"]
                    reference = reference.get("skip_binder", reference)
                    self.used.add((("method", reference["id"], kind["Trait"][1]),
                                   self.arguments(generics) + self.arguments(reference["generics"])))
                for key, item in ("TraitImpl", "impl"), ("Global", "global"):
                    if isinstance(node.get(key), dict) and "generics" in node[key]:
                        self.used.add(((item, node[key]["id"]), self.arguments(node[key]["generics"])))
                for key, child in node.items():
                    if key == "Array" and isinstance(child, list) and len(child) == 3:
                        todo += zip(child, ("type", "constant", "trait"))
                    elif key == "Slice" and isinstance(child, list) and len(child) == 2:
                        todo += zip(child, ("type", "trait"))
                    elif key not in ("span", "name", "item_meta", "comments", "on_unwind"):
                        todo.append((child, hint if key == "skip_binder" else self.HINTS.get(key)))
                continue
            for kind, value in found:
                if (kind, number) in seen:
                    continue
                seen.add((kind, number))
                if kind == "type":
                    self.types.add(self.crate.ty({"Value": [number, value]}, Anything()))
                if kind == "constant":
                    todo += [(value[0], None), (value[1], "type")]
                else:
                    todo.append((value, None))

    def instances(self, target, parameters):
        """The types that stand for these parameters of the type target, by number, wherever a value of it may
        be dropped: in the crate, and in the generic items that it uses, for what stands for the parameters
        of these. None if they are not all known."""
        found = set()
        need = {}  # the parameters of an item that stand in it for those of target
        hidden = set()  # the methods for whose own parameters this holds
        change = True

        def demand(item, ty):
            nonlocal change
            if ty[0] == "other" or item[0] == "global" and self.crate.globals[item[1]]["src"] != "Normal":
                # A use of the constant of a trait does not name the constant.
                raise Unverified("it is not known what stands for a parameter")
            if ty not in found:
                found.add(ty)
                change = True
            for var in variables(ty):
                if "Free" in var and var["Free"] not in need.setdefault(item, set()):
                    need[item].add(var["Free"])
                    change = True
                elif "Bound" in var and item[0] in ("fun", "global"):
                    raise Unverified("it uses a type under a binder")

        try:
            inside = {ty: [t for t in expand(self.crate, ty) if t[1] == target]
                      for types, _ in self.items.values() for ty in types}
            while change:
                change = False
                for item, (types, used) in self.items.items():
                    for ty in types:
                        for use in inside[ty]:
                            for i in parameters:
                                demand(item, use[2][i])
                    for other, arguments in used:
                        if other[0] == "method":
                            if other[1:] in hidden:
                                for ty in arguments:
                                    demand(item, ty)
                        else:
                            for i in tuple(need.get(other, ())):
                                demand(item, arguments[i])
                for method, implementations in self.methods.items():
                    for item, function, arguments in implementations:
                        for i in tuple(need.get(("fun", function), ())):
                            demand(item, arguments[i])
                            if method not in hidden and any("Bound" in v for v in variables(arguments[i])):
                                hidden.add(method)
                                change = True
                # An implementation has the provided methods of its trait.
                for number, (trait, arguments) in self.given.items():
                    for i in tuple(need.get(("trait", trait), ())):
                        demand(("impl", number), arguments[i])
        except (Unverified, IndexError, KeyError):
            return None
        return found


def variables(ty):
    """The type parameters in a type."""
    if ty[0] == "param":
        return [json.loads(ty[1])]
    if ty[0] == "adt":
        return [v for t in ty[2] for v in variables(t)]
    return variables(ty[1]) if ty[0] in ("array", "slice", "pointer") else []


def expand(crate, ty):
    """The user-defined types in a type, also as the types of fields."""
    found, seen, todo = [], set(), [ty]
    while todo:
        ty = todo.pop()
        if ty in seen:
            continue
        seen.add(ty)
        if len(seen) > MAX_TYPES:
            # A field may use its own type with ever larger arguments.
            raise Unverified("the types of its uses have no end")
        if ty[0] in ("array", "slice", "pointer"):
            todo.append(ty[1])
        if ty[0] != "adt":
            continue
        todo.extend(ty[2])
        decl = crate.types.get(ty[1])
        if ty[4] or not decl:
            continue
        found.append(ty)
        if len(ty[2]) != len(decl["generics"]["types"]):
            raise Unverified("a use of the type lacks parameters")
        if one(decl["kind"])[0] in ("Struct", "Enum", "Union"):
            todo.extend(crate.fields(decl, ty))
    return found


def arguments(crate, types):
    """The numbers of the types whose drop may run where a value of one of these types drops one of what
    stands for its parameters. types tells the parameters by number. A crate lacks the implementation of
    Drop of a type that it only names, so a translation must look for those of these types."""
    instances, found = Instances(crate), set()
    for number, parameters in types.items():
        for ty in instances.instances(number, parameters) or ():
            found |= {t[1] for t in expand(crate, ty)}
    return found


def unsafe_instances(crate, types, known):
    """Those of these types, by number, for whose parameters the crate uses a type whose drop may have
    effects, although a value of the type drops values of the parameter: types gives the numbers of such
    parameters, for every type whose implementation of Drop is verified. known tells whether each of
    arguments() implements Drop."""

    def harmless(ty, seen=()):
        if ty[0] in ("scalar", "never", "param", "pointer"):
            return True
        if ty in seen:
            # The drops of a recursive type may not end.
            return False
        if ty[0] in ("array", "slice"):
            return harmless(ty[1], seen)
        if ty[0] != "adt" or len(seen) == MAX_DEPTH:
            return False
        if ty[4]:
            return all(harmless(t, (*seen, ty)) for t in ty[2])
        decl = crate.types.get(ty[1])
        if not decl or len(ty[2]) != len(decl["generics"]["types"]):
            return False
        # The fields of an opaque type are not known.
        kind = one(decl["kind"])[0]
        if known.get(ty[1], True) and ty[1] not in types or kind not in ("Struct", "Enum", "Union"):
            return False
        return all(harmless(ty[2][i], (*seen, ty)) for i in types.get(ty[1], ())) and (
            kind not in ("Struct", "Enum") or all(harmless(f, (*seen, ty)) for f in crate.fields(decl, ty)))

    instances, found = Instances(crate), set()
    for number, parameters in types.items():
        if parameters:
            uses = instances.instances(number, parameters)
            if uses is None or not all(map(harmless, uses)):
                found.add(number)
    return found
