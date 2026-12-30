//! Lists the production functions of source files with their lines, for `cargo lawful impact` and
//! `probe`: every function with a body that the shipping build compiles, so not the items that
//! [`normalize`](super::normalize) removes.

use super::normalize::{
    gated, impl_item_attrs, is_scope, item_gated, parse_scope, trait_item_attrs,
};
use syn::{ImplItem, Item, TraitItem, Type, spanned::Spanned};

/// A function with a body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Function {
    /// As the report of `cargo lawful audit` displays it: `name`, `Type::name` or `<Type as Trait>::name`.
    pub name: String,
    /// Its first and last line, attributes and doc comment included.
    pub lines: (usize, usize),
    pub is_async: bool,
    /// The inline modules around it, outermost first.
    pub modules: Vec<String>,
    /// `fn`, `method` of an implementation, or `trait` for a provided method of a trait.
    pub kind: &'static str,
    /// A digest of its tokens without its doc comment: equal for two versions that differ only in
    /// comments and formatting.
    pub digest: u64,
}

/// The digest of an item's tokens, doc comments left out.
fn digest(attrs: &[syn::Attribute], rest: proc_macro2::TokenStream) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    for attr in attrs.iter().filter(|attr| !attr.path().is_ident("doc")) {
        quote::quote!(#attr).to_string().hash(&mut hasher);
    }
    rest.to_string().hash(&mut hasher);
    hasher.finish()
}

/// The last identifier of the path of a type, without its arguments.
fn type_name(ty: &Type) -> String {
    match ty {
        Type::Path(path) => path
            .path
            .segments
            .last()
            .map_or_else(|| "_".into(), |segment| segment.ident.to_string()),
        Type::Reference(reference) => type_name(&reference.elem),
        Type::Paren(paren) => type_name(&paren.elem),
        Type::Group(group) => type_name(&group.elem),
        _ => "_".into(),
    }
}

fn tokens(function: &syn::ItemFn) -> proc_macro2::TokenStream {
    let (vis, sig, block) = (&function.vis, &function.sig, &function.block);
    quote::quote!(#vis #sig #block)
}

fn walk(
    items: &[Item],
    modules: &mut Vec<String>,
    found: &mut Vec<Function>,
    ignored_features: &[String],
) {
    let lines = |span: proc_macro2::Span| (span.start().line, span.end().line);
    for item in items {
        if item_gated(item, ignored_features) {
            continue;
        }
        match item {
            Item::Fn(function) => found.push(Function {
                name: function.sig.ident.to_string(),
                lines: lines(function.span()),
                is_async: function.sig.asyncness.is_some(),
                modules: modules.clone(),
                kind: "fn",
                digest: digest(&function.attrs, tokens(function)),
            }),
            Item::Impl(implementation) => {
                let ty = type_name(&implementation.self_ty);
                let owner = match &implementation.trait_ {
                    Some((_, path, _)) => format!(
                        "<{ty} as {}>",
                        path.segments
                            .last()
                            .map_or_else(|| "_".into(), |segment| segment.ident.to_string())
                    ),
                    None => ty,
                };
                for inner in &implementation.items {
                    if let ImplItem::Fn(function) = inner
                        && !gated(impl_item_attrs(inner), ignored_features)
                    {
                        found.push(Function {
                            name: format!("{owner}::{}", function.sig.ident),
                            lines: lines(function.span()),
                            is_async: function.sig.asyncness.is_some(),
                            modules: modules.clone(),
                            kind: "method",
                            digest: digest(&function.attrs, {
                                let (vis, sig, block) =
                                    (&function.vis, &function.sig, &function.block);
                                quote::quote!(#vis #sig #block)
                            }),
                        });
                    }
                }
            }
            Item::Trait(declaration) => {
                for inner in &declaration.items {
                    if let TraitItem::Fn(function) = inner
                        && function.default.is_some()
                        && !gated(trait_item_attrs(inner), ignored_features)
                    {
                        found.push(Function {
                            name: format!("{}::{}", declaration.ident, function.sig.ident),
                            lines: lines(function.span()),
                            is_async: function.sig.asyncness.is_some(),
                            modules: modules.clone(),
                            kind: "trait",
                            digest: digest(&function.attrs, {
                                let (sig, block) = (&function.sig, &function.default);
                                quote::quote!(#sig #block)
                            }),
                        });
                    }
                }
            }
            Item::Mod(module) => {
                if let Some((_, inner)) = &module.content {
                    modules.push(module.ident.to_string());
                    walk(inner, modules, found, ignored_features);
                    modules.pop();
                }
            }
            Item::Macro(invocation) if is_scope(&invocation.mac) => {
                // The lines of the items of a stability_scope! are those of the file: the macro's
                // tokens keep their spans.
                if let Some(scope) = parse_scope(invocation.mac.tokens.clone()) {
                    walk(&scope.items, modules, found, ignored_features);
                }
            }
            _ => {}
        }
    }
}

/// The production functions of a source file.
pub fn functions(source: &str, ignored_features: &[String]) -> Result<Vec<Function>, String> {
    let file = syn::parse_file(source).map_err(|err| err.to_string())?;
    let mut found = Vec::new();
    walk(&file.items, &mut Vec::new(), &mut found, ignored_features);
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::functions;

    #[test]
    fn comments_do_not_change_the_digest() {
        let digest = |source| functions(source, &[]).unwrap()[0].digest;
        let base = digest("fn f() -> u8 { 1 }");
        assert_eq!(
            base,
            digest("/// Doc.\nfn f() -> u8 {\n    // why\n    1\n}")
        );
        assert_ne!(base, digest("fn f() -> u8 { 2 }"));
        assert_ne!(base, digest("#[inline]\nfn f() -> u8 { 1 }"));
    }

    #[test]
    fn lists_production_functions_with_their_lines() {
        let source = "\
fn free() {}
struct A;
impl A {
    /// Doc.
    async fn put(&self) {
        let _ = 1;
    }
    #[cfg(test)]
    fn only_tests(&self) {}
}
impl Clone for A {
    fn clone(&self) -> Self { A }
}
trait T {
    fn required(&self);
    fn provided(&self) {}
}
#[cfg(lawful)]
mod lawful { fn law() -> bool { true } }
mod inner { pub fn deep() {} }
";
        let found: Vec<_> = functions(source, &[])
            .unwrap()
            .into_iter()
            .map(|f| (f.name, f.lines, f.is_async, f.modules.join("::"), f.kind))
            .collect();
        assert_eq!(
            found,
            vec![
                ("free".to_string(), (1, 1), false, String::new(), "fn"),
                ("A::put".to_string(), (4, 7), true, String::new(), "method"),
                (
                    "<A as Clone>::clone".to_string(),
                    (12, 12),
                    false,
                    String::new(),
                    "method"
                ),
                (
                    "T::provided".to_string(),
                    (16, 16),
                    false,
                    String::new(),
                    "trait"
                ),
                (
                    "deep".to_string(),
                    (20, 20),
                    false,
                    "inner".to_string(),
                    "fn"
                ),
            ]
        );
    }
}
