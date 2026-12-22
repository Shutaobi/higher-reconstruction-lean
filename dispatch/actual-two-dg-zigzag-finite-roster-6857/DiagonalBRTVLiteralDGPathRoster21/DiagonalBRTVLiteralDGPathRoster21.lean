import HigherReconstruction.HHBCAnchorPath

/-! The finite roster of an actual signed dg zigzag. The vertices are the
original bundled dg algebras, not a list of unrelated models. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local.NativeMiddle
open HHBarMap COS
open scoped Classical

variable {k : Type} [Field k] {A B C : AlgebraDG k}

def dgPathRoster21 (p : Zigzag A B) : Finset (AlgebraDG k) := by
  induction p with
  | nil => exact {A}
  | @fwd B C p e ih => exact insert C ih
  | @bwd B C p e ih => exact insert C ih

theorem dgPathRoster_fwd21 (p : Zigzag A B) (e : Edge B C) :
    dgPathRoster21 (p.fwd e) = insert C (dgPathRoster21 p) := rfl

theorem dgPathRoster_bwd21 (p : Zigzag A B) (e : Edge C B) :
    dgPathRoster21 (p.bwd e) = insert C (dgPathRoster21 p) := rfl

theorem dgPathRoster_start21 (p : Zigzag A B) : A ∈ dgPathRoster21 p := by
  induction p with
  | nil => exact Finset.mem_singleton_self A
  | @fwd B C p e ih =>
    rw [dgPathRoster_fwd21, Finset.mem_insert]
    exact Or.inr ih
  | @bwd B C p e ih =>
    rw [dgPathRoster_bwd21, Finset.mem_insert]
    exact Or.inr ih

theorem dgPathRoster_stop21 (p : Zigzag A B) : B ∈ dgPathRoster21 p := by
  cases p with
  | nil => exact Finset.mem_singleton_self A
  | fwd p e =>
    rw [dgPathRoster_fwd21]
    exact Finset.mem_insert_self _ _
  | bwd p e =>
    rw [dgPathRoster_bwd21]
    exact Finset.mem_insert_self _ _

#print axioms dgPathRoster21
#print axioms dgPathRoster_fwd21
#print axioms dgPathRoster_bwd21
#print axioms dgPathRoster_start21
#print axioms dgPathRoster_stop21
end HigherReconstruction.HHPrimitive.Anchor.Local.NativeMiddle
end
