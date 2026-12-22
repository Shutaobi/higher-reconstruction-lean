import HigherReconstruction.DiagonalSection31DROriginalOddRelativePathLinear31
import HigherReconstruction.OddRoofGaugeUnit
import HigherReconstruction.HHBarMap

/-! The actual corrected operator on the original odd bar words
preserves suspended degree.  The Laurent period sign is used only
as a diagonal scalar on words, not identified with that degree. -/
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

private theorem actualOddPeriodFlip_preserves_suspended31 {j : ℤ} {x : W P}
    (hx : x ∈ Homogeneous k (gr P) j) :
    actualOddPeriodFlip31 P x ∈ Homogeneous k (gr P) j := by
  change parity (chargeQ : E P → ℤ) x ∈ Homogeneous k (gr P) j
  apply map_mem_of_single (parity (chargeQ : E P → ℤ)) x
  intro w hw
  have hgrade : degree (gr P) (FreeMonoid.toList w) = j :=
    (Finsupp.mem_supported k x).mp hx hw
  have hword := word_grade (k:=k) (gr P) (FreeMonoid.toList w)
  rw [hgrade] at hword
  change parity (chargeQ : E P → ℤ) (word (k:=k) (FreeMonoid.toList w)) ∈ Homogeneous k (gr P) j
  rw [parity_word]
  exact (Homogeneous k (gr P) j).smul_mem _ hword

variable [CharZero k] (f : Arrays P) (hf : GaugeData P f)

theorem actualOddRelativeGaugeDeviation_preserves_suspended31 {j : ℤ} {x : W P}
    (hx : x ∈ Homogeneous k (gr P) j) :
    ((actualOddRelativeGauge31 P f hf).toLinearMap - 1) x ∈ Homogeneous k (gr P) j := by
  let S : Submodule k (W P) := Homogeneous k (gr P) j
  let A : Module.End k (W P) := deviation f
  let s := actualOddPeriodFlip31 P
  have aStable : ∀ {y : W P}, y ∈ S → A y ∈ S := by
    intro y hy
    exact step_grade hf.graded hy
  have sStable : ∀ {y : W P}, y ∈ S → s y ∈ S := by
    intro y hy
    exact actualOddPeriodFlip_preserves_suspended31 P hy
  rw [actualOddRelativeGauge_dev_read31 P f hf x]
  exact actualOddExpandedGaugeInv_mem31 P f hf S aStable
    (S.sub_mem (sStable (aStable (sStable hx))) (aStable hx))

theorem actualOddCorrectedGauge_preserves_suspended31 {j : ℤ} {x : W P}
    (hx : x ∈ Homogeneous k (gr P) j) :
    actualOddCorrectedGauge31 P f hf x ∈ Homogeneous k (gr P) j := by
  let S : Submodule k (W P) := Homogeneous k (gr P) j
  let D : Module.End k (W P) := (actualOddRelativeGauge31 P f hf).toLinearMap - 1
  let C := actualOddRelativeBarPath31 P f hf (2:k)⁻¹
  let r := actualOddRelativePathBound31 P f hf x
  have hstep : ∀ {y : W P}, y ∈ S → D y ∈ S := by
    intro y hy
    exact actualOddRelativeGaugeDeviation_preserves_suspended31 P f hf hy
  have cut : C x = pathAt D r (2:k)⁻¹ x :=
    actualOddRelativeBarPath_at_cut31 P f hf (2:k)⁻¹ x r le_rfl
  have hC : C x ∈ S := by
    rw [cut]
    exact path_stable hstep hx r (2:k)⁻¹
  have hs : deviation f (C x) + C x ∈ S := S.add_mem (step_grade hf.graded hC) hC
  change (expand f (C x) - C x) + C x ∈ S at hs
  rw [sub_add_cancel] at hs
  exact hs

theorem actualOddCorrectedGauge_read_graded31 :
    HigherReconstruction.HHBarMap.Graded (gr P) (gr P)
      (Characteristic.read (actualOddCorrectedGauge31 P f hf)) := by
  intro w _ b hb
  let Γ := actualOddCorrectedGauge31 P f hf
  have hΓ : Γ (word w) ∈ Homogeneous k (gr P) (degree (gr P) w) :=
    actualOddCorrectedGauge_preserves_suspended31 P f hf (word_grade (gr P) w)
  have hn := Finsupp.mem_support_iff.mp hb
  change corestrict (Γ (word w)) b ≠ 0 at hn
  rw [corestrict_coeff,coeff_eval] at hn
  have hg : degree (gr P) [b] = degree (gr P) w :=
    (Finsupp.mem_supported k _).mp hΓ (Finsupp.mem_support_iff.mpr hn)
  simpa [degree] using hg

#print axioms actualOddRelativeGaugeDeviation_preserves_suspended31
#print axioms actualOddCorrectedGauge_preserves_suspended31
#print axioms actualOddCorrectedGauge_read_graded31
end HigherReconstruction.OddRoof.Taylor.Prism
end
