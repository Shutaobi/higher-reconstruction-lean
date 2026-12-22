import HigherReconstruction.HHBarCharHExtSquare
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

def first (k I : Type*) [Field k] [Fintype I] :
    Exterior k I →ₗ[k] (I → k) where
  toFun x i := aug (read (Periodic k) i x) 0
  map_add' x y := by
    funext i
    rw [map_add,map_add]
    rfl
  map_smul' a x := by
    funext i
    rw [← IsScalarTower.algebraMap_smul (Periodic k) a x,map_smul,map_smul,smul_eq_mul]
    change (AddMonoidAlgebra.single (0:ℤ) a * aug (read (Periodic k) i x)) 0 =
      a * aug (read (Periodic k) i x) 0
    rw [AddMonoidAlgebra.single_mul_apply,neg_zero,zero_add]

theorem first_vanish (x y : Exterior k I) (hx : IsNilpotent x) (hy : IsNilpotent y) :
    first k I (x*y) = 0 := by
  funext i
  change aug (read (Periodic k) i (x*y)) 0 = 0
  rw [read_prod,map_add,map_mul,map_mul,aug_sign,
    (wedge_nil_iff x).mp hx,(wedge_nil_iff y).mp hy,mul_zero,zero_mul,add_zero]
  rfl

theorem first_kill {x : Exterior k I} (hx : x ∈ Intrinsic.square k (Exterior k I)) :
    first k I x = 0 := Intrinsic.kill _ first_vanish hx

theorem first_theta (i j : I) :
    first k I (theta k i) j = if j=i then 1 else 0 := by
  change aug (CliffordAlgebra.contractLeft (LinearMap.proj j)
    (CliffordAlgebra.ι (0 : QuadraticForm (Periodic k) (I → Periodic k))
      (Pi.single i 1))) 0 = _
  rw [CliffordAlgebra.contractLeft_ι,AlgHom.commutes,Algebra.algebraMap_self_apply,
    LinearMap.proj_apply]
  by_cases h : j=i
  · subst j;rw [Pi.single_eq_same,if_pos rfl,AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.single_apply,if_pos rfl]
  · rw [Pi.single_eq_of_ne h,if_neg h];rfl

def sectionOne (f : I → k) : Exterior k I := ∑ i, f i • theta k i

theorem section_grade (f : I → k) : sectionOne f ∈ piece k I 1 :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (f i) (theta_one i)

theorem section_value (f : I → k) : first k I (sectionOne f) = f := by
  rw [sectionOne,map_sum]
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · rw [map_smul,Pi.smul_apply,first_theta,if_pos rfl,smul_eq_mul,mul_one]
  · intro i _ hi;rw [map_smul,Pi.smul_apply,first_theta,if_neg (Ne.symm hi),smul_zero]
  · simp

#print axioms first_kill
#print axioms section_value
end HExt
end HigherReconstruction.Characteristic.K
