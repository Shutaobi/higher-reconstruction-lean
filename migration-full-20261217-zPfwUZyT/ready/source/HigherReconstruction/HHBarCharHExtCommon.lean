import HigherReconstruction.HHBarCharHExtAction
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

def Commutes (x : DiagonalOrdinary.E R I) : Prop := ∀ i : I, delta (read R i) x = 0

theorem read_read (i j : I) : delta (read R i) (read R j) = 0 := by
  rw [read,read,Residual.take,Residual.take,delta_apply,parity_contract,
    Point.negmul,sub_neg_eq_add,contract_anticommutes]

theorem image_commutes (z : Λ R I) : Commutes (represent R I z) := by
  refine Residual.axes (fun x => Commutes (represent R I x)) ?_ ?_ ?_ ?_ z
  · intro i
    rw [map_one,delta_apply,map_one,one_mul,mul_one,sub_self]
  · intro x y hx hy i
    rw [map_add,map_add,hx i,hy i,add_zero]
  · intro r x hx i
    rw [map_smul,map_smul,hx i,smul_zero]
  · intro j x hx i
    rw [letter,delta_mul,read_read,hx i,mul_zero,zero_mul,zero_add]

theorem vacuum {x : DiagonalOrdinary.E R I} (h : Commutes x) :
    x 1 = aug (x 1) • 1 := by
  apply Residual.scalar_of_killed
  intro i
  have e := h i
  rw [delta_apply,sub_eq_zero] at e
  rw [← Module.End.mul_apply,show Residual.take R i * x = parity x * read R i from e,
    Module.End.mul_apply,show read R i 1 = 0 from CliffordAlgebra.contractLeft_one 0 _,map_zero]

theorem double {x : DiagonalOrdinary.E R I} (h : Commutes x)
    (t : ∀ i : I, delta (make R i) x = 0) :
    x = scalar (aug (x 1)) := by
  apply LinearMap.ext
  intro z
  let a := aug (x 1)
  have first : x 1 = a • 1 := vacuum h
  have second : parity x 1 = a • 1 := by
    change KoszulWick.sign (x (KoszulWick.sign 1)) = a • 1
    rw [map_one,first,map_smul,map_one]
  rw [scalar_apply]
  suffices H : x z = a • z ∧ parity x z = a • z from H.1
  refine Residual.axes (fun z => x z = a • z ∧ parity x z = a • z)
    ⟨first,second⟩ ?_ ?_ ?_ z
  · rintro u v ⟨c,d⟩ ⟨e,f⟩
    rw [map_add,map_add,c,d,e,f,smul_add]
    exact ⟨rfl,rfl⟩
  · rintro b u ⟨c,d⟩
    rw [map_smul,map_smul,c,d,smul_comm b a]
    exact ⟨rfl,rfl⟩
  · rintro i u ⟨c,d⟩
    have e := t i
    have f := Car.flip (parity_wedge _) e
    rw [delta_apply,sub_eq_zero] at e
    rw [delta_apply,parity_twice,sub_eq_zero] at f
    change x (make R i u) = a • make R i u ∧ parity x (make R i u) = a • make R i u
    rw [← Module.End.mul_apply x,← f,Module.End.mul_apply,d,map_smul,
        ← Module.End.mul_apply (parity x),← e,Module.End.mul_apply,c,map_smul]
    exact ⟨rfl,rfl⟩

theorem scalar_weight (a : Periodic k) (h : wt n (scalar a : DiagonalMixed.End k I)) :
    Mono n a := by
  let j := DiagonalExterior.vacuum (Fintype.card I)
  have e := h j j
  rwa [add_sub_cancel_right,scalar_apply,map_smul,Finsupp.smul_apply,Module.Basis.repr_self,
    Finsupp.single_eq_same,smul_eq_mul,mul_one] at e

#print axioms image_commutes
#print axioms double
#print axioms scalar_weight

end HExt
end HigherReconstruction.Characteristic.K
