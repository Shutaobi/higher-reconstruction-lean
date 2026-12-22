import HigherReconstruction.HHBarSmithPiBase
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


open Axis Axis.Residual DiagonalEnriched
open HigherReconstruction.BarCoderivation (koszulSign)
open HigherReconstruction.BarTriangular (Letters Words word expand)
open HigherReconstruction.HHBarMap (unary unary_single)
open HigherReconstruction.Characteristic.Unfold (Parity Fiber Bucket)
namespace KoszulModel
variable {d : Bool} {x y : ordinary k I}
set_option maxRecDepth 3500
/-! The odd operators Wᵢ+ΣβᵢⱼCⱼ generate the whole exterior module
from its vacuum for *every* coefficient matrix. In particular no
quadratic term needs to be discarded when differentiating Smith's d. -/
namespace SmithPi
open AxisSwap
open HigherReconstruction.Characteristic.Residual (axes)
variable (β : I → I → k)

def raising (i : I) : End₀ k I := Wg k i + ∑ j, β i j • Ct k j

theorem raising_odd (i : I) : parity (raising β i) = -raising β i := by
  rw [raising,← decomp_C,Wg,map_add,parity_wedge,parity_contract,neg_add]

theorem car_raise (i j : I) :
    Ct k j * raising β i + raising β i * Ct k j = if j=i then 1 else 0 := by
  have t : Ct k j * contract (rowAll (β i)) + contract (rowAll (β i)) * Ct k j = 0 :=
    contract_anticommutes _ _
  rw [raising,← decomp_C,mul_add,add_mul,add_add_add_comm,AxisSwap.car,t,add_zero]

inductive Orbit (β : I → I → k) : E₀ k I → Prop
  | start : Orbit β 1
  | add (x y) : Orbit β x → Orbit β y → Orbit β (x+y)
  | scale (a : k) (x) : Orbit β x → Orbit β (a • x)
  | step (i : I) (x) : Orbit β x → Orbit β (raising β i x)

theorem orbit_zero : Orbit β 0 := by
  simpa using Orbit.scale (0:k) 1 (Orbit.start (β:=β))

theorem orbit_sub {x y : E₀ k I} (hx : Orbit β x) (hy : Orbit β y) : Orbit β (x-y) := by
  simpa [sub_eq_add_neg] using Orbit.add _ _ hx (Orbit.scale (-1:k) y hy)

theorem orbit_sum {v : I → E₀ k I} (h : ∀ i, Orbit β (v i)) :
    Orbit β (∑ i, v i) := by
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact orbit_zero _
  | @insert i s hi ih => rw [Finset.sum_insert hi];exact Orbit.add _ _ (h i) ih

theorem orbit_contract (j : I) {x : E₀ k I} (h : Orbit β x) : Orbit β (Ct k j x) := by
  induction h with
  | start =>
    have e : Ct k j 1 = 0 := CliffordAlgebra.contractLeft_one 0 _
    rw [e]
    exact orbit_zero _
  | add x y _ _ a c => rw [map_add];exact Orbit.add _ _ a c
  | scale r x _ a => rw [map_smul];exact Orbit.scale _ _ a
  | step i x hx ih =>
    have e := eq_sub_of_add_eq (car_raise β i j)
    rw [← Module.End.mul_apply,e,LinearMap.sub_apply,Module.End.mul_apply]
    apply orbit_sub _ _ (Orbit.step i _ ih)
    split
    · exact hx
    · exact orbit_zero _

theorem orbit_all (x : E₀ k I) : Orbit β x := by
  refine axes (Orbit β) .start Orbit.add Orbit.scale ?_ x
  intro i y hy
  have e : Wg k i y = raising β i y - ∑ j, β i j • Ct k j y := by
    rw [raising,LinearMap.add_apply,LinearMap.sum_apply]
    simp only [LinearMap.smul_apply,add_sub_cancel_right]
  change Orbit β (Wg k i y)
  rw [e]
  exact orbit_sub β (.step _ _ hy) (orbit_sum β fun j =>
    Orbit.scale _ _ (orbit_contract β j hy))

#print axioms car_raise
#print axioms orbit_contract
#print axioms orbit_all
end SmithPi
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
