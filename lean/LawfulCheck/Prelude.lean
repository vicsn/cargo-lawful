module

public import Aeneas

/-! The pinned Aeneas build names its result monad `RustM`. This makes it the Aeneas library's
`Result`. `cargo lawful` includes this module in every extraction. -/

@[expose] public section

namespace Aeneas.Std
abbrev RustM := Result
namespace RustM
export Aeneas.Std.Result (ok fail)
end RustM
end Aeneas.Std
