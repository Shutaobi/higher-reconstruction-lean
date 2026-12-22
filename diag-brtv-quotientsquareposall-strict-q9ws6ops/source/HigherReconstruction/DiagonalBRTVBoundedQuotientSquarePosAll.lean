import HigherReconstruction.DiagonalBRTVBoundedQuotientSquarePosPure

/-! Extend the checked positive-output component from pure length-one
tensors to the whole native length-one direct sum. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct DirectSum

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private abbrev AllSlice (q : ℤ) (i : OneIdx K) :=
  (block k K i.1.val 0 B (q+1-i.2) : Type (u+1)) ⊗[k]
    (block k K A 0 i.1.val i.2 : Type (u+1))

theorem internalOne_square (q : ℤ) :
    (internalOne k K (A:=A) (B:=B) (q+1)).comp (internalOne k K q) = 0 := by
  classical
  apply DirectSum.linearMap_ext (R:=k) (M:=AllSlice k K (A:=A) (B:=B) q)
  intro i
  apply TensorProduct.ext'
  intro x y
  cases x with
  | up g =>
    cases y with
    | up f =>
      change internalOne k K (q+1) (internalOne k K q (onePure k K q i g f)) = 0
      exact internalOne_square_pure k K q i g f

#print axioms internalOne_square

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
