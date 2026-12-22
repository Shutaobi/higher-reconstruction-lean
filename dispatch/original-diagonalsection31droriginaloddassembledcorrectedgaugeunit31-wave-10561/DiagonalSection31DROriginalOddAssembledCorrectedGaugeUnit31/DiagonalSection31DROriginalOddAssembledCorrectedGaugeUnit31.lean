import HigherReconstruction.DiagonalSection31DROriginalOddRelativeDeviationUnit31
import HigherReconstruction.DiagonalSection31DROriginalOddRelativePathLinear31
import HigherReconstruction.OddRoofGaugeUnit

/-! Strict normalization of the actual assembled correction on the
original bar words. Conserving the unit and degenerate supports
proves strictness of its cogenerator read, without yet identifying
the whole map with expansion of that read. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.ContactFormal.BarLog
open Gauge

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable (P : Palette k I) (f : Arrays P) (hf : GaugeData P f)

theorem actualOddCorrectedGauge_wordNormalization31 :
    let u : E P := (P.u,0)
    let Γ := actualOddCorrectedGauge31 P f hf
    (Γ (word ([] : List (E P))) = word []) ∧ Γ (word [u]) = word [u] ∧
      ∀ {x : W P}, x ∈ Degenerate k u → Γ x ∈ Degenerate k u := by
  let u : E P := (P.u,0)
  let S : Submodule k (W P) := Degenerate k u
  let D : Module.End k (W P) := (actualOddRelativeGauge31 P f hf).toLinearMap - 1
  let C := actualOddRelativeBarPath31 P f hf (2:k)⁻¹
  let Γ := actualOddCorrectedGauge31 P f hf
  obtain ⟨h0,h1,hD⟩ := actualOddRelativeGaugeDeviation_normal31 P f hf
  have hstable : ∀ {x : W P}, x ∈ S → D x ∈ S := hD
  have fixed (x : W P) (hx : D x = 0) : C x = x := by
    let q := actualOddRelativePathBound31 P f hf x
    have cut : C x = pathAt D q (2:k)⁻¹ x :=
      actualOddRelativeBarPath_at_cut31 P f hf (2:k)⁻¹ x q le_rfl
    exact cut.trans (path_fixes hx q (2:k)⁻¹)
  have preserves {x : W P} (hx : x ∈ S) : C x ∈ S := by
    let q := actualOddRelativePathBound31 P f hf x
    have cut : C x = pathAt D q (2:k)⁻¹ x :=
      actualOddRelativeBarPath_at_cut31 P f hf (2:k)⁻¹ x q le_rfl
    rw [cut]
    exact path_stable hstable hx q (2:k)⁻¹
  change Γ (word ([] : List (E P))) = word [] ∧ Γ (word [u]) = word [u] ∧
    ∀ {x : W P}, x ∈ S → Γ x ∈ S
  refine ⟨?_, ?_, ?_⟩
  · change expand f (C (word ([] : List (E P)))) = word []
    exact (congrArg (expand f) (fixed (word []) h0)).trans
      (by simpa only [word_nil] using expand_empty f)
  · have hfu : f [u] = Finsupp.single u (1:k) := hf.strict.unit
    change expand f (C (word [u])) = word [u]
    rw [fixed (word [u]) h1,expand_singleton,hfu,letter_single,one_smul]
  · intro x hx
    change expand f (C x) ∈ S
    exact expand_preserves_degenerate f hf.strict.higher hf.strict.unit (preserves hx)

theorem actualOddCorrectedGauge_read_strict31 :
    HigherReconstruction.HHBarMap.Strict (P.u,0) (P.u,0)
      (Characteristic.read (actualOddCorrectedGauge31 P f hf)) := by
  obtain ⟨_,h₁,hD⟩ := actualOddCorrectedGauge_wordNormalization31 P f hf
  refine ⟨?_, ?_⟩
  · change corestrict (actualOddCorrectedGauge31 P f hf (word [(P.u,0)])) =
      Finsupp.single (P.u,0) 1
    rw [h₁,corestrict_word]
  · intro w hu hw
    change corestrict (actualOddCorrectedGauge31 P f hf (word w)) = 0
    exact core_deg (hD (supported_word ⟨hu,hw⟩))

theorem actualOddCorrectedGauge_read_empty31 :
    Characteristic.read (actualOddCorrectedGauge31 P f hf) [] = 0 := by
  have h₀ := (actualOddCorrectedGauge_wordNormalization31 P f hf).1
  change corestrict (actualOddCorrectedGauge31 P f hf (word ([] : List (E P)))) = 0
  rw [h₀,corestrict_word]

#print axioms actualOddCorrectedGauge_wordNormalization31
#print axioms actualOddCorrectedGauge_read_strict31
#print axioms actualOddCorrectedGauge_read_empty31
end HigherReconstruction.OddRoof.Taylor.Prism
end
