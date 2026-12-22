import D5ActualAffineEndTopRestrictionLinear

/-! An affine-open End action restricts over either path through the same
intermediate affine open. This is the relative Čech face equality on
the real sheaf, not an identification via a chosen isomorphic module. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules} {W V Z : X.Opens}
variable {B : Type u} [CommRing B]

theorem NativeOriginalAtlasOverlapData.chartEndRestrictLinear_comp
    (D : NativeOriginalAtlasOverlapData T W W)
    (C : NativeOriginalAtlasOverlapData T V V)
    (a : B →+* chartRing (⊤ : X.Opens)) (h : V ≤ W) (g : Z ≤ V)
    (f : NativeActualEndOnOpen T W) :
    C.chartEndRestrictLinear a g (D.chartEndRestrictLinear a h f) =
      D.chartEndRestrictLinear a (g.trans h) f := by
  let P := C.chartEndFromTop (D.chartEndRestrictLinear a h f)
  let Q := nativeActualAtlasLocalEnd_restrict h (D.chartEndFromTop f).val
  have top : P.val.on V le_rfl = Q.on V le_rfl := P.property
  exact C.localEnd_agreeAt_of_top P.val Q top Z g

#print axioms NativeOriginalAtlasOverlapData.chartEndRestrictLinear_comp
end HigherReconstruction.D5ActualAffine
end
