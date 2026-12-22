import D5ActualAffineEndCoverRowMaps

/-! Closed degree-zero End data agrees on all actual pair subopens.
This is the same original sheaf on a true affine chart and true pair,
not a replacement pair overlap or a positivity claim. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {T : X.Modules} {I : Type v}
variable {B : Type u} [CommRing B]

def nativeActualAffineEndCoverLocalFamily
    (U : I → X.Opens) (D : ∀ i, NativeOriginalAtlasOverlapData T (U i) (U i))
    (f : ∀ i, NativeActualEndOnOpen T (U i)) (i : I) : AtlasLocalEnd T (U i) :=
  ((D i).chartEndFromTop (f i)).val

theorem nativeActualAffineEndCoverLocalFamily_agree
    (a : B →+* chartRing (⊤ : X.Opens)) (U : I → X.Opens)
    (D : ∀ i, NativeOriginalAtlasOverlapData T (U i) (U i))
    (overlap : ∀ i j, NativeOriginalAtlasOverlapData T (U i) (U j))
    (f : ∀ i, NativeActualEndOnOpen T (U i))
    (closed : nativeActualAffineEndCoverDifference a U D f = 0) :
    ∀ i j, AtlasLocalEndsAgree
      (nativeActualAffineEndCoverLocalFamily U D f i) (nativeActualAffineEndCoverLocalFamily U D f j) := by
  intro i j
  have e := congrFun closed (i,j)
  rw [nativeActualAffineEndCoverDifference_apply] at e
  exact (overlap i j).agreeFromTop _ _ (sub_eq_zero.mp e)

#print axioms nativeActualAffineEndCoverLocalFamily
#print axioms nativeActualAffineEndCoverLocalFamily_agree
end HigherReconstruction.D5ActualAffine
end
