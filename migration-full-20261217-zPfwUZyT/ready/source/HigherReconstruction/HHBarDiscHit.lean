import HigherReconstruction.HHBarDiscDerivative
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

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.Unfold
namespace Monomial
variable [CharZero k]

/-! One contraction decreases exterior degree by one, over every word.
Repeated derivatives on an internal scalar vertex or on the unit vanish. -/

namespace Graph

theorem diff_wedge (i : I) (v : List I) :
    diff k i (wedge k v) ∈ layer k I ((v.length:ℤ)-1) := by
  induction v with
  | nil =>
    change diff k i 1 ∈ _
    rw [diff_one]
    exact Submodule.zero_mem _
  | cons a v ih =>
    rw [wedge_cons,diff_mul,List.length_cons,Nat.cast_succ,add_sub_cancel_right]
    refine Submodule.sub_mem _ ?_ ?_
    · by_cases h : i=a
      · subst a;rw [Pi.single_eq_same,one_smul]; exact layer_gen _
      · rw [Pi.single_eq_of_ne h,zero_smul]; exact Submodule.zero_mem _
    · have g : theta k a ∈ layer k I 1 := by
        simpa only [wedge,List.map_singleton,List.prod_singleton,List.length_singleton,
          Nat.cast_one] using layer_gen (k:=k) [a]
      simpa only [show 1+((v.length:ℤ)-1)=(v.length:ℤ) by omega] using layer_mul g ih

theorem diff_layer (i : I) {x : Exterior k I} (hx : x ∈ layer k I p) :
    diff k i x ∈ layer k I (p-1) := by
  refine Submodule.span_induction (p:=fun x _ => diff k i x ∈ layer k I (p-1))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v,rfl,rfl⟩
    exact diff_wedge i v
  · dsimp only;rw [map_zero];exact Submodule.zero_mem _
  · intros _ _ _ _ a b; rw [map_add]; exact Submodule.add_mem _ a b
  · intro r x _ a
    rw [← IsScalarTower.algebraMap_smul (Periodic k) r x,map_smul,
      IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ r a

def hit : List I → Exterior k I → Exterior k I
  | [],x => x
  | a::v,x => hit v (diff k a x)

theorem hit_zero (v : List I) : hit v (0:Exterior k I) = 0 := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [hit,map_zero,ih]

theorem hit_one {v : List I} (h : v ≠ []) : hit v (1:Exterior k I) = 0 := by
  cases v with
  | nil => contradiction
  | cons a v => rw [hit,diff_one,hit_zero]

theorem hit_layer (v : List I) {x : Exterior k I} (hx : x ∈ layer k I p) :
    hit v x ∈ layer k I (p - v.length) := by
  induction v generalizing p x with
  | nil => simpa [hit] using hx
  | cons a v ih =>
    rw [hit,List.length_cons,Nat.cast_succ,show p - ((v.length:ℤ)+1)=p-1-v.length by omega]
    exact ih (diff_layer a hx)

end Graph

#print axioms Graph.diff_layer
#print axioms Graph.hit_layer
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
