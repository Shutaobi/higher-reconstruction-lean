import HigherReconstruction.HHBarCharHExtUnaryOrder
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

open Intrinsic
namespace Unary
universe w'
variable {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]
    {a b c : ℕ} {x y z : X}
set_option linter.unusedSectionVars false
variable [CharZero k]
def letters (k I : Type*) [Field k] [Fintype I] [DecidableEq I] :
    (I → k) →ₗ[k] Exterior k I where
  toFun := sectionOne
  map_add' := section_add
  map_smul' a f := by
    simp only [sectionOne,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,
      smul_smul]

theorem letters_order (v : I → k) : sectionOne v ∈ exactX k I 1 :=
  Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ (v i) (letter_exact i))

theorem pure_degree {x : Exterior k I} (o : x ∈ exactX k I 1) (d : x ∈ piece k I 1) :
    sectionOne (first k I x) = x := by
  symm
  apply sub_eq_zero.mp
  apply (evenLayers k I).separate (Submodule.sub_mem (exactX k I 1) o (letters_order _))
  apply tail_square
  exact (even_kernel _ (Submodule.sub_mem _ d (section_grade _))).mp
    (by rw [map_sub,section_value,sub_self])

theorem pure_aug {x : Exterior k I} (o : x ∈ exactX k I 0) :
    x = aug x • 1 := by
  apply sub_eq_zero.mp
  exact (evenLayers k I).separate
    (Submodule.sub_mem (exactX k I 0) o (over _ (in_exact []))) (length_tail (HExt.remainder x))

theorem pure_cross {x : Exterior k I} (o : x ∈ exactX k I 1) (d : x ∈ piece k I 0) :
    x=0 := by
  have e : aug x=0 := by
    refine exact_induction (fun z => aug z=0) o ?_ (map_zero _) ?_ ?_
    · intro w e
      cases w with
      | nil => contradiction
      | cons i w => rw [wedge_cons,map_mul,theta,aug_ι,zero_mul]
    · intro u v hu hv;rw [map_add,hu,hv,zero_add]
    · intro r u hu;rw [map_smul,hu,smul_zero]
  exact (evenLayers k I).separate o (tail_square (zero_square d e))

theorem pure_odd {x : Exterior k I} (o : x ∈ exactX k I 0) (d : x ∈ piece k I 1) :
    x=0 := by
  rw [pure_aug o,odd_aug d (by decide),zero_smul]

theorem pure_constant {x : Exterior k I} (o : x ∈ exactX k I 0) (d : x ∈ piece k I 0) :
    x=aug x 0 • (1:Exterior k I) := by
  calc
    x = aug x • 1 := pure_aug o
    _ = _ := by conv_lhs => rw [aug_constant d,IsScalarTower.algebraMap_smul]

def U (k I : Type*) [Field k] : Exterior k I := period k 1 • (1:Exterior k I)

theorem u_order : U k I ∈ exactX k I 0 := over _ (in_exact [])

theorem u_degree : U k I ∈ piece k I 2 := by
  rw [U,Algebra.smul_def,mul_one]
  exact piece_laurent (Mono.single _ _ (by decide))

theorem u_aug : aug (U k I) 1 = 1 := by
  have e : aug (U k I) = period k 1 := by rw [U,map_smul,map_one,smul_eq_mul,mul_one]
  rw [e]
  exact Finsupp.single_eq_same

theorem u_nonzero : U k I ≠ 0 := by
  intro h
  have t := u_aug (k:=k) (I:=I)
  rw [h,map_zero] at t
  exact zero_ne_one t

theorem pure_period {x : Exterior k I} (o : x ∈ exactX k I 0) (d : x ∈ piece k I 2) :
    x=aug x 1 • U k I := by
  have e : aug x = algebraMap k (Periodic k) (aug x 1) * period k 1 := by
    change aug x = AddMonoidAlgebra.single 0 (aug x 1) * AddMonoidAlgebra.single 1 1
    rw [AddMonoidAlgebra.single_mul_single,zero_add,mul_one]
    exact (aug_weight d).pack
  calc
    x = aug x • 1 := pure_aug o
    _ = _ := by
      conv_lhs => rw [e,mul_smul,IsScalarTower.algebraMap_smul]
      rfl

#print axioms pure_degree
#print axioms pure_period
#print axioms pure_cross
end Unary
end HExt
end HigherReconstruction.Characteristic.K
