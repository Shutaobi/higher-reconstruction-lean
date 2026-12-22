import HigherReconstruction.DiagonalSection31DROriginalOddGaugeInverseRead31
import HigherReconstruction.OddRoofGaugeUnit

/-! Normalization on the literal words of the actual relative gauge.
The old adjusted Taylor map is strict; its relative gauge has to be
checked separately before taking the same assembled half-power. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open Gauge

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

private theorem actualOddPeriodFlip_preservesDegenerate31 (u : E P) {x : W P}
    (hx : x ∈ Degenerate k u) : actualOddPeriodFlip31 P x ∈ Degenerate k u := by
  change parity (chargeQ : E P → ℤ) x ∈ Degenerate k u
  apply map_mem_of_single (parity (chargeQ : E P → ℤ)) x
  intro w hw
  have hword : u ∈ FreeMonoid.toList w ∧ 2 ≤ (FreeMonoid.toList w).length :=
    (Finsupp.mem_supported k x).mp hx hw
  change parity (chargeQ : E P → ℤ) (word (k:=k) (FreeMonoid.toList w)) ∈ Degenerate k u
  rw [parity_word]
  exact (Degenerate k u).smul_mem _ (supported_word hword)

variable [CharZero k]

theorem actualOddRelativeGaugeDeviation_normal31 (f : Arrays P) (hf : GaugeData P f) :
    let u : E P := (P.u,0)
    let D : Module.End k (W P) := (actualOddRelativeGauge31 P f hf).toLinearMap - 1
    D (word ([] : List (E P))) = 0 ∧ D (word [u]) = 0 ∧
    ∀ {x : W P}, x ∈ Degenerate k u → D x ∈ Degenerate k u := by
  let u : E P := (P.u,0)
  let s := actualOddPeriodFlip31 P
  let A : Module.End k (W P) := deviation f
  let D : Module.End k (W P) := (actualOddRelativeGauge31 P f hf).toLinearMap - 1
  let S : Submodule k (W P) := Degenerate k u
  change D (word ([] : List (E P))) = 0 ∧ D (word [u]) = 0 ∧ ∀ {x : W P}, x ∈ S → D x ∈ S
  have sStable : ∀ {x : W P}, x ∈ S → s x ∈ S :=
    fun hx => actualOddPeriodFlip_preservesDegenerate31 P u hx
  have aStable : ∀ {x : W P}, x ∈ S → A x ∈ S := fun hx => step_deg hf.strict hx
  have aEmpty : A (word ([] : List (E P))) = 0 := step_empty f
  have aUnit : A (word [u]) = 0 := step_one hf.strict
  have sEmpty : s (word ([] : List (E P))) = word [] := by
    change parity (chargeQ : E P → ℤ) (word ([] : List (E P))) = word []
    simpa only [word_nil] using (parity_one (k:=k) (chargeQ : E P → ℤ))
  have sUnit : s (word [u]) = word [u] := by
    change parity (chargeQ : E P → ℤ) (word [u]) = word [u]
    rw [parity_word]
    simp [degree,chargeQ,koszulSign,u]
  have readD (x : W P) : D x = (actualOddExpandedGaugeIso31 P f hf).symm
      (s (A (s x)) - A x) := actualOddRelativeGauge_dev_read31 P f hf x
  refine ⟨?_, ?_, ?_⟩
  · simp only [readD,sEmpty,aEmpty,map_zero,sub_zero]
  · simp only [readD,sUnit,aUnit,map_zero,sub_zero]
  · intro x hx
    rw [readD x]
    exact actualOddExpandedGaugeInv_mem31 P f hf S aStable
      (S.sub_mem (sStable (aStable (sStable hx))) (aStable hx))

#print axioms actualOddRelativeGaugeDeviation_normal31
end HigherReconstruction.OddRoof.Taylor.Prism
end
