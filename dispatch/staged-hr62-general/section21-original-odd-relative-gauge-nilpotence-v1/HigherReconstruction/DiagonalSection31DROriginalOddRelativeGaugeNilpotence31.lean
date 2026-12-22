import HigherReconstruction.DiagonalSection31DROriginalOddGaugeInverseRead31
import HigherReconstruction.OddRoofGaugeTri

/-! The same relative gauge is locally, not globally, unipotent.
The actual period flip leaves the word support unchanged up to scalar
multiplication, and the exact inverse preserves the earlier-word cut. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.ContactFormal.BarLog
open Gauge

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

private theorem actualOddPeriodFlip_mem_supported31 {p : List (E P) → Prop} {z : W P}
    (hz : z ∈ Supported k p) : actualOddPeriodFlip31 P z ∈ Supported k p := by
  apply (Finsupp.mem_supported k _).mpr
  intro w hw
  have hmem : w ∈ z.support := by
    apply Finsupp.mem_support_iff.mpr
    intro he
    apply Finsupp.mem_support_iff.mp hw
    have h := coeff_parity (chargeQ : E P → ℤ) (FreeMonoid.toList w) z
    change actualOddPeriodFlip31 P z w =
      koszulSign k (degree chargeQ (FreeMonoid.toList w)) • z w at h
    rw [h,he,smul_zero]
  exact (Finsupp.mem_supported k _).mp hz hmem

variable [CharZero k] (f : Arrays P) (hf : GaugeData P f)

theorem actualOddRelativeGaugeDeviationTriangular31 :
    Triangular ((actualOddRelativeGauge31 P f hf).toLinearMap - 1) (order P) := by
  intro w v hw
  let S : Submodule k (W P) := Supported k (Earlier (order P) v)
  let N : Module.End k (W P) := deviation f
  let s := actualOddPeriodFlip31 P
  let F : Module.End k (W P) := (actualOddRelativeGauge31 P f hf).toLinearMap - 1
  have hstep : ∀ {z : W P}, z ∈ S → N z ∈ S := by
    intro z hz
    exact earlier_step (triangle P hf) hz
  have hbase : N (word v) ∈ S := earlier_start (triangle P hf) v
  have hword : s (word v) = koszulSign k (degree chargeQ v) • word v :=
    parity_word (chargeQ : E P → ℤ) v
  have hs : N (s (word v)) ∈ S := by
    rw [hword,map_smul]
    exact S.smul_mem _ hbase
  have hdiff : s (N (s (word v))) - N (word v) ∈ S :=
    S.sub_mem (actualOddPeriodFlip_mem_supported31 P hs) hbase
  have hF : F (word v) ∈ S := by
    change ((actualOddRelativeGauge31 P f hf).toLinearMap - 1) (word v) ∈ S
    rw [actualOddRelativeGauge_dev_read31 P f hf (word v)]
    exact actualOddExpandedGaugeInv_mem31 P f hf S hstep hdiff
  have wmem : FreeMonoid.ofList w ∈ (F (word v)).support :=
    Finsupp.mem_support_iff.mpr hw
  exact (Finsupp.mem_supported k _).mp hF wmem

theorem actualOddRelativeGaugeDeviationNilpotent31 :
    LocallyNilpotent ((actualOddRelativeGauge31 P f hf).toLinearMap - 1) :=
  triangular_locally_nilpotent _ (order P) (Fintype.card I) (order_cap P)
    (actualOddRelativeGaugeDeviationTriangular31 P f hf)

#print axioms actualOddRelativeGaugeDeviationTriangular31
#print axioms actualOddRelativeGaugeDeviationNilpotent31
end HigherReconstruction.OddRoof.Taylor.Prism
end
