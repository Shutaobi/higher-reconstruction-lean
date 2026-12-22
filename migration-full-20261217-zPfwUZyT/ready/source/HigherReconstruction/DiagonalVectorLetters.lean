import HigherReconstruction.DiagonalVectorAxes
import HigherReconstruction.DiagonalVectorBracket

/-! # The derivation as a linear map on the full matrix alphabet -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open scoped Classical
open FormalSeriesPartial
namespace Vector
variable (j : I) (x y : ordinary k I)
open DiagonalBar (Grade letter₀)
local notation "All" => L k (∅ : Finset I)
local notation "readM" => decode k (∅ : Finset I)

theorem all_good' (hx : wt p x) : x ∈ good k ∅ p :=
  ⟨hx,fun i hi => by simp at hi⟩

theorem letter_exists (v : All) : field j (readM v) ∈ LinearMap.range readM := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]; exact Submodule.zero_mem _
  | add u v a b => rw [map_add,map_add]; exact Submodule.add_mem _ a b
  | single i r => exact add_mem (all_good' _ (weight j _ (decode_atom i r).1))

def unary (j : I) : Module.End k All where
  toFun v := (letter_exists j v).choose
  map_add' u v := by
    apply injective
    rw [(letter_exists j (u+v)).choose_spec,map_add,map_add,map_add,
      (letter_exists j u).choose_spec,(letter_exists j v).choose_spec]
  map_smul' c v := by
    apply injective
    change readM (letter_exists j (c • v)).choose = readM (c • (letter_exists j v).choose)
    rw [(letter_exists j (c • v)).choose_spec,map_smul,map_smul,map_smul,
      (letter_exists j v).choose_spec]

theorem read_unary (v : All) : readM (unary j v) = field j (readM v) :=
  (letter_exists j v).choose_spec

theorem unary_preserves : Corrected.Preserves g (unary (k:=k) j) := by
  intro p v hv
  have e : readM v ∈ good k ∅ (p+1) := iff_degree.mpr fun i hi => by
    have h := hv i hi
    unfold g at h
    omega
  have d : readM (unary j v) ∈ good k ∅ (p+1) := by
    rw [read_unary]
    exact all_good' _ (weight j _ e.1)
  intro i hi
  rw [g,iff_degree.mp d i hi,add_sub_cancel_right]

theorem unary_product (v w : All) :
    unary j (product k ∅ v w) = product k ∅ (unary j v) w + product k ∅ v (unary j w) := by
  apply injective
  rw [map_add,decode_mul,decode_mul,read_unary,read_unary,read_unary,decode_mul,field_mul]

#print axioms unary
#print axioms unary_preserves
#print axioms unary_product
end Vector
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
