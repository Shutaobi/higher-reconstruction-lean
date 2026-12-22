import HigherReconstruction.DiagonalBRTVBoundedQuotientWordEpsilonContractible31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatHZeroCategory31

/-! The actual H⁰ category kills the indicated K-objects. No assertion
that this realizes a specified localization or comparison is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop)

theorem wordHZeroIdentityK31 (X : BoundedCoh R) (hX : K X) :
    wordHZeroIdentity31 k K X = 0 :=
  wordHZeroIdentityClassK31 k K X hX

theorem wordHZeroCategoryHomToK31 (X Y : WordHZeroObj31 k K) (hY : K Y.model) :
    Subsingleton (X ⟶ Y) := by
  refine ⟨fun a b => ?_⟩
  exact (wordHZeroToK31 k K (A:=X.model) Y.model hY a).trans
    (wordHZeroToK31 k K (A:=X.model) Y.model hY b).symm

theorem wordHZeroCategoryHomFromK31 (X Y : WordHZeroObj31 k K) (hX : K X.model) :
    Subsingleton (X ⟶ Y) := by
  refine ⟨fun a b => ?_⟩
  exact (wordHZeroFromK31 k K (B:=Y.model) X.model hX a).trans
    (wordHZeroFromK31 k K (B:=Y.model) X.model hX b).symm

open SYStalk.StalkBounded in
theorem wordHZeroOrdinaryFactorK31 {M N T : Coh R}
    (f : M.M →ₗ[R] N.M) (g : N.M →ₗ[R] T.M) (hN : K (object N)) :
    wordHZeroOrdinary31 k K (g.comp f) = 0 := by
  rw [← wordHZeroOrdinary31_comp k K f g]
  rw [wordHZeroToK31 k K (A:=object M) (object N) hN (wordHZeroOrdinary31 k K f)]
  exact map_zero (wordHZeroComp31 k K (object M) (object N) (object T) (wordHZeroOrdinary31 k K g))

#print axioms wordHZeroIdentityK31
#print axioms wordHZeroCategoryHomToK31
#print axioms wordHZeroCategoryHomFromK31
#print axioms wordHZeroOrdinaryFactorK31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
