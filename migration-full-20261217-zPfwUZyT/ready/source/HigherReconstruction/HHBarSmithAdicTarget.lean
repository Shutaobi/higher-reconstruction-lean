import HigherReconstruction.HHBarSmithAdicDefect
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
namespace SmithAdic
open scoped Classical
open SmithPi (reduce reduce_entry)
variable {t u v a : Plain k I} {m n p q : ℕ} {f g : P k I}
/-! A deep formal splitting is precisely what is needed for the two
jets in this correction argument. The potential itself may vanish. -/
open AxisSwap

theorem order1 (e : constantCoeff f = 0) : (1:ENat) ≤ f.order := by
  apply MvPowerSeries.nat_le_order (n:=1)
  intro α h
  rw [(Finsupp.degree_eq_zero_iff α).mp (by omega),coeff_zero_eq_constantCoeff,e]

theorem order2 (e : f ∈ IsLocalRing.maximalIdeal (P k I)^2) :
    (2:ENat) ≤ f.order := by
  rw [pow_two] at e
  refine Submodule.mul_induction_on (C:=fun g : P k I => (2:ENat) ≤ g.order) e ?_ ?_
  · intro a ha b hb
    rw [show (2:ENat) = 1+1 by norm_num]
    exact (add_le_add (order1 (maximal_zero ha)) (order1 (maximal_zero hb))).trans le_order_mul
  · intro a b ha hb
    exact (le_min ha hb).trans min_order_le_add

theorem deep_scale (e : f ∈ IsLocalRing.maximalIdeal (P k I)^2) (t : Plain k I) :
    High 2 (f • t) := by
  apply High.of_coeff
  intro i j α h
  rw [coeffs_smul]
  apply MvPowerSeries.coeff_of_lt_order
  have v : (α.degree:ENat) < (2:ENat) := by exact_mod_cast h
  exact lt_of_lt_of_le v (((order2 e).trans (le_self_add : f.order ≤ f.order + (coeffs t i j).order)).trans le_order_mul)

theorem difference_smith (d : Deep b) : High 2 (smithD b - L k I) := by
  have q : High 2 (contract (rowAll b)) := by
    rw [decomp_C]
    intro n hn
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => deep_scale (d i) _ n hn
  rw [L_sum,smithD,decomp_W]
  rw [show -(∑ i : I, (X i : P k I) • Wg (P k I) i + contract (rowAll b)) -
      -(∑ i : I, (X i : P k I) • Wg (P k I) i) = 0 - contract (rowAll b) by abel]
  exact (High.zero 2).sub q

theorem target (s : Splits F b) (d : Deep b) : Starts F (smithD b) := by
  refine ⟨smithD_odd b,smithD_square s,High.of_origin (SmithPi.reduce_D d.clean),?_⟩
  have r := difference_smith d 1 (by decide)
  rw [map_sub,sub_eq_zero,homogeneous_L] at r
  exact r

#print axioms difference_smith
#print axioms target
end SmithAdic
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
