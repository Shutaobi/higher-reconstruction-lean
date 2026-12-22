import HigherReconstruction.HHBarCharResidualOdd
import HigherReconstruction.HHBarCharSupport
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

def dualize (R I : Type*) [CommRing R] [Fintype I] : (I → R) →ₗ[R] Module.Dual R (I → R) where
  toFun := rowAll
  map_add' x y := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.add_apply,rowAll_apply,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.smul_apply,rowAll_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
      mul_assoc,RingHom.id_apply]

/-- On θᵢ the action is the actual contraction ιᵢ, not its symbol. -/
def represent (R I : Type*) [CommRing R] [Fintype I] :
    Λ R I →ₐ[R] DiagonalOrdinary.E R I :=
  ExteriorAlgebra.lift R ⟨contract.comp (dualize R I),fun _ => contract_sq _⟩

abbrev make (R : Type*) [CommRing R] (i : I) := Residual.put R i
abbrev read (R : Type*) [CommRing R] (i : I) := Residual.take R i

theorem letter (i : I) (z : Λ R I) :
    represent R I (make R i z) = read R i * represent R I z := by
  rw [make,Residual.put,wedge_apply,map_mul,represent,ExteriorAlgebra.lift_ι_apply]
  change contract (rowAll (Pi.single i 1 : I → R)) * _ = _
  rw [row_single]

theorem on_one (z : Λ R I) : represent R I z 1 = aug z • 1 := by
  refine Residual.axes (fun z => represent R I z 1 = aug z • 1) ?_ ?_ ?_ ?_ z
  · simp
  · intro x y hx hy;rw [map_add,LinearMap.add_apply,hx,hy,map_add,add_smul]
  · intro a x hx;rw [map_smul,LinearMap.smul_apply,hx,map_smul,smul_assoc]
  · intro i x hx
    rw [letter,Module.End.mul_apply,hx,map_smul,Residual.put,wedge_apply,map_mul,aug_ι,
      zero_mul,zero_smul,show read R i 1 = 0 from CliffordAlgebra.contractLeft_one 0 _,smul_zero]

theorem lower_read (j i : I) (f : DiagonalOrdinary.E R I) :
    delta (make R j) (read R i * f) =
      (if i=j then f else 0) - read R i * delta (make R j) f := by
  rw [make,read,Residual.put,Residual.take,Car.lower_left,LinearMap.proj_apply]
  by_cases h : i=j
  · subst j;rw [Pi.single_eq_same,one_smul,if_pos rfl]
  · rw [Pi.single_eq_of_ne h,zero_smul,if_neg h]

theorem derivative (j : I) (z : Λ R I) :
    represent R I (read R j z) = delta (make R j) (represent R I z) := by
  refine Residual.axes (fun z => represent R I (read R j z) =
    delta (make R j) (represent R I z)) ?_ ?_ ?_ ?_ z
  · dsimp only
    rw [show read R j 1 = 0 from CliffordAlgebra.contractLeft_one 0 _,map_zero,map_one,
      delta_apply,map_one,one_mul,mul_one,sub_self]
  · intro x y hx hy;rw [map_add,map_add,map_add,map_add,hx,hy]
  · intro a x hx;rw [map_smul,map_smul,map_smul,map_smul,hx]
  · intro i x hx
    change represent R I (Residual.take R j (Residual.put R i x)) = _
    rw [Residual.take_put,map_sub,letter,letter,lower_read]
    change _ - read R i * represent R I (read R j x) = _
    rw [hx]
    split <;> simp

theorem faithful : Function.Injective (represent R I) := by
  have h0 (z : Λ R I) (h : represent R I z = 0) : z=0 := by
    refine Residual.detect (fun x => represent R I x=0) ?_ ?_ z h
    · intro x hx i
      rw [derivative,hx,map_zero]
    · intro x hx
      have e := on_one x
      rw [hx,LinearMap.zero_apply] at e
      have h' := congrArg aug e
      rwa [map_zero,map_smul,map_one,smul_eq_mul,mul_one,eq_comm] at h'
  intro x y e
  exact sub_eq_zero.mp (h0 (x-y) (by rw [map_sub,e,sub_self]))

#print axioms faithful
#print axioms derivative

end HExt
end HigherReconstruction.Characteristic.K
