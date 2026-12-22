import HigherReconstruction.DiagonalBRTVBoundedQuotientDMInnerN
import HigherReconstruction.DiagonalBRTVBoundedQuotientDMOuterN
import HigherReconstruction.DiagonalBRTVBoundedQuotientDMBaseN

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

theorem internal_mergeN_anticommute (A : BoundedCoh R) (n : ℕ) :
    ∀ (X : BoundedCoh R) (q : ℤ),
      (internalN k K A n X (q+1)).comp (mergeN k K A n X q) +
        (mergeN k K A n X (q+1)).comp (internalN k K A (n+1) X q) = 0 := by
  induction n with
  | zero =>
    intro X q
    exact dmN_base_zero k K (A:=A) (B:=X) q
  | succ n ih =>
    intro X q
    rw [mergeN_succ k K (A:=A) (B:=X) n q, mergeN_succ k K (A:=A) (B:=X) n (q+1),
      LinearMap.comp_add, LinearMap.add_comp, add_add_add_comm,
      dmOuter_all k K (A:=A) (B:=X) n q, dmInner_all k K (A:=A) (B:=X) n q ih, add_zero]

#print axioms internal_mergeN_anticommute
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
