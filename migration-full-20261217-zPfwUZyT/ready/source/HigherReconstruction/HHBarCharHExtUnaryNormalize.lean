import HigherReconstruction.HHBarCharHExtUnaryFiltered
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

namespace Filtered
variable {P : Layers k X} {Q : Layers k Y} (F : Filtered P Q) (G : Filtered Q P)
    (h : ∀ x, G.map (F.map x) = x)

def strict : Filtered P Q where
  map := F.lead
  mul := F.lead_mul
  preserve hx := Q.part le_rfl (F.lead_mem hx)

include h in
theorem lead_inv (x : X) : G.lead (F.lead x) = x := by
  refine P.all (fun u => G.lead (F.lead u) = u) x ?_ ?_ ?_
  · intro a u hu
    refine G.lead_unique (F.lead_mem hu) hu ?_
    have r := G.sends (F.higher hu)
    rw [map_sub,h] at r
    rw [←neg_sub]
    exact Submodule.neg_mem _ r
  · dsimp only;rw [map_zero,map_zero]
  · intro u v a b;rw [map_add,map_add,a,b]

def normalized : X →ₗ[k] X := G.lead.comp F.map

include h in
theorem strict_raise (hx : x ∈ P.slice a) : F.normalized G x - x ∈ P.tail (a+1) := by
  have r : G.lead (F.map x - F.lead x) ∈ P.tail (a+1) := G.strict.sends (F.higher hx)
  rw [map_sub,F.lead_inv G h] at r
  exact r

include h in
theorem raise (hx : x ∈ P.tail a) : F.normalized G x - x ∈ P.tail (a+1) := by
  refine P.reduce (fun v => F.normalized G v-v ∈ P.tail (a+1)) hx ?_ ?_ ?_
  · intro n e v hv; exact P.drop (Nat.succ_le_succ e) (F.strict_raise G h hv)
  · dsimp only;rw [map_zero,sub_zero];exact Submodule.zero_mem _
  · intro u v g q;rw [map_add,add_sub_add_comm];exact Submodule.add_mem _ g q

theorem normalized_mul (x y : X) : F.normalized G (x*y) = F.normalized G x * F.normalized G y := by
  simp only [normalized,LinearMap.comp_apply,F.mul,G.lead_mul]

def strictIso (fg : ∀ y, F.map (G.map y)=y) (gf : ∀ x, G.map (F.map x)=x) :
    Intrinsic.Total k X Y where
  e := { F.lead with
    invFun := G.lead
    left_inv := F.lead_inv G gf
    right_inv := G.lead_inv F fg }
  mul := F.lead_mul

#print axioms raise
#print axioms strictIso
end Filtered
end Unary
end HExt
end HigherReconstruction.Characteristic.K
