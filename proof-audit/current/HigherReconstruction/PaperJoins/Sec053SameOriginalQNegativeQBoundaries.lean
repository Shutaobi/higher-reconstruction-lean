import HigherReconstruction.PaperJoins.Sec025OriginalCobarDGCategory
import HigherReconstruction.HHBarCutCohomology

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OneObjectCobarSigns

open BarTriangular HHBarMap DiagonalTower
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw.Composable
open ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21

variable {k J O : Type} [Field k] {H : Incidence J O} {g : J → ℤ} {u : O → J} {m : Ops k J}
variable (V : Objectwise H g u m) (o : O)
private abbrev C := originalCobarCochain21 V o o
private abbrev S := originalCobarSlice21 V o o
private abbrev Q := originalCobarQuotD21 V o o

/-- Same underlying element in the same slice. We do not identify the
+d and -d complexes by an identity chain map. -/
theorem signedCobarClosed_iff53 (n : ℤ) (x : S V o n) :
    (-(Q V o)) x.val = 0 ↔ (C V o).d n x = 0 := by
  constructor
  · intro h
    apply Subtype.ext
    change Q V o x.val = 0
    exact neg_eq_zero.mp h
  · intro h
    change -(Q V o x.val) = 0
    exact neg_eq_zero.mpr (congrArg Subtype.val h)

/-- A primitive for +q is negated for the -q total algebra, keeping
the class and the represented unary element fixed in either direction. -/
theorem signedCobarBoundary_iff53 (n : ℤ) (x : S V o (n+1)) :
    (∃ z : S V o n, (C V o).d n z = x) ↔
      ∃ z ∈ S V o n, (-(Q V o)) z = x.val := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨-z.val, (S V o n).neg_mem z.property, ?_⟩
    change -(Q V o (-z.val)) = x.val
    rw [map_neg, neg_neg]
    exact congrArg Subtype.val h
  · rintro ⟨z,hz,h⟩
    refine ⟨⟨-z,(S V o n).neg_mem hz⟩,Subtype.ext ?_⟩
    change Q V o (-z) = x.val
    rw [map_neg]
    exact h

/-- The actual zero-class test in COS.At.H is exactly the native class
test used by the previously verified DiagonalTower.Quasi.detect. -/
theorem signedCobarClass_zero_iff53 (n : ℤ)
    (x : DGSide.At.cycles (S V o) (-(Q V o)) (n+1)) :
    (DGSide.At.boundaries (S V o) (-(Q V o)) (n+1)).mkQ x = 0 ↔
      ∃ z : S V o n, (C V o).d n z = ⟨x.val,x.property.1⟩ := by
  rw [DGSide.At.zero_iff, add_sub_cancel_right]
  exact (signedCobarBoundary_iff53 V o n ⟨x.val,x.property.1⟩).symm

#print axioms signedCobarClosed_iff53
#print axioms signedCobarBoundary_iff53
#print axioms signedCobarClass_zero_iff53
end HigherReconstruction.HHPrimitive.COS.OneObjectCobarSigns
end
