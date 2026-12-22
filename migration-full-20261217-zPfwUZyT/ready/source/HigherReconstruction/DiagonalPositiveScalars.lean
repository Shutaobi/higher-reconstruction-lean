import HigherReconstruction.DiagonalPositiveAugment

/-!
# Explicit boundaries of F and all Fᵢ

The primitive of gᵢ is u⁻¹ξᵢ, of total degree −1. Thus every element
of the kernel of the Tjurina quotient has a representative with
strictly positive exterior degree.
-/
namespace HigherReconstruction.DiagonalZero
noncomputable section
open CompletedDiagonalOperators CompletedDiagonalCliffordMap CompletedDiagonalFormal
open CompletedDiagonalSpecialization CompletedDiagonalSymbol CompletedMixedReduction
open CompletedMixedCoordinates CorrectedCycleLifts CorrectedLiftProduct
open FormalDiagonalHessian FormalSeriesPartial KoszulHessian SpecializedDiagonalWeights
open DiagonalWeights DiagonalEnd
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
open DiagonalWick DiagonalWord DiagonalTower DiagonalForms KoszulExteriorCone DiagonalExterior
variable (F : P k I)
open DiagonalClasses DiagonalComparison DiagonalEnriched
variable [CharZero k]

open LaurentEvaluateOne

def constMap (k I : Type*) [Field k] : P k I →+* targetExt k I :=
  (algebraMap (Target k I) (targetExt k I)).comp (algebraMap (P k I) (Target k I))

omit [CharZero k] [Fintype I] [DecidableEq I] in
theorem const_single (a : P k I) :
    constMap k I a = AddMonoidAlgebra.single (0:ℤ) a • (1 : targetExt k I) :=
  Algebra.algebraMap_eq_smul_one (AddMonoidAlgebra.single (0:ℤ) a)

omit [CharZero k] [Fintype I] [DecidableEq I] in
theorem const_aug (a : P k I) :
    aug (constMap k I a) = AddMonoidAlgebra.single (0:ℤ) a := by
  rw [const_single,map_smul,map_one,smul_eq_mul,mul_one]

def constant (a : P k I) : Z F := by
  have h : Form (Axis k I) 0 (constMap k I a) := by
    rw [const_single]
    exact .smul (Mono.single _ _ (rfl : (2:ℤ)*0=0)) (.one _)
  refine ⟨⟨_,h⟩,?_⟩
  apply Subtype.ext
  change DiagonalWick.koszul F (constMap k I a) = 0
  rw [const_single,map_smul,DiagonalWick.koszul,CliffordAlgebra.contractLeft_one,smul_zero]

theorem by_value {x y : Z F} (h : x.val.val = y.val.val) : x=y :=
  Subtype.ext (Subtype.ext h)

def scalars : P k I →+* A F where
  toFun a := cls0 F (constant F a)
  map_zero' := by
    rw [← map_zero (cls0 F)]
    exact congrArg (cls0 F) (by_value F (map_zero (constMap k I)))
  map_one' := by
    change cls0 F (constant F 1) = cls0 F (oneCycle F)
    exact congrArg (cls0 F) (by_value F (map_one (constMap k I)))
  map_add' a b := by
    rw [← map_add]
    exact congrArg (cls0 F) (by_value F (map_add (constMap k I) a b))
  map_mul' a b := by
    rw [cls_mul]
    exact congrArg (cls0 F) (by_value F (map_mul (constMap k I) a b))

theorem quotient_scalars (a : P k I) :
    quotient F (scalars F a) = Ideal.Quotient.mk (contact F) a := by
  change quotient F (cls0 F (constant F a)) = _
  rw [quotient_cls]
  change Ideal.Quotient.mk (contact F) (evalOne _ (aug (constMap k I a))) = _
  rw [const_aug,evalOne_single]

theorem quotient_onto : Function.Surjective (quotient F) := by
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨scalars F a,quotient_scalars F a⟩

#print axioms scalars
#print axioms quotient_scalars
#print axioms quotient_onto
end
end HigherReconstruction.DiagonalZero
