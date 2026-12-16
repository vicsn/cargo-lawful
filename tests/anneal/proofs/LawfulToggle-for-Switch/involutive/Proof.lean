-- Written by cargo lawful: prove Expected.claim for the law involutive of toggles::parent::LawfulToggle for toggles::child::Switch.
module
prelude
public import Expected
import Anneal.MirWp

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

public theorem verify : Expected.claim := by
  sorry

end Proof
