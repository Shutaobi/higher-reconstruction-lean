import HigherReconstruction.DiagonalAngularRealTwoAerialAmbientReflection
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial
open Set MeasureTheory

/-- The actual chart predicate, not a modified integration domain. -/
def slotDomain : Set (Chart ℝ 1 0) :=
  {q | (∀ i, 0 < (aerial q i).2) ∧ Function.Injective (aerial q) ∧
    StrictMono (fun j => q (.inr j))}

/-- Unscaled real Lebesgue in the original graph-slot coordinates. -/
def slotVolume : MeasureTheory.Measure (Chart ℝ 1 0) :=
  MeasureTheory.Measure.pi (fun _ : Slot 1 0 => (volume : MeasureTheory.Measure ℝ))

def actualOpenChartVolume : MeasureTheory.Measure (OpenChart ℝ 1 0) :=
  MeasureTheory.Measure.comap
    (Subtype.val : OpenChart ℝ 1 0 → Chart ℝ 1 0) slotVolume

private def axesReindex : (Fin 2 → ℝ) ≃ᵐ Chart ℝ 1 0 :=
  MeasurableEquiv.piCongrLeft (fun _ : Slot 1 0 => ℝ) axes

/-- Coordinates in the same horizontal/vertical order already checked for rows. -/
def pairCoords : Chart ℝ 1 0 ≃ᵐ ℝ × ℝ :=
  axesReindex.symm.trans MeasurableEquiv.finTwoArrow

theorem pairCoords_apply (q : Chart ℝ 1 0) :
    pairCoords q = (q (axes 0), q (axes 1)) := by
  have h (i : Fin 2) : axesReindex.symm q i = q (axes i) :=
    Equiv.piCongrLeft_symm_apply (fun _ : Slot 1 0 => ℝ) axes q i
  change (axesReindex.symm q 0, axesReindex.symm q 1) = _
  exact Prod.ext (h 0) (h 1)

theorem pairCoords_preimage : pairCoords ⁻¹' literalDomain = slotDomain := by
  ext q
  change pairCoords q ∈ literalDomain ↔ q ∈ slotDomain
  rw [pairCoords_apply]
  exact (chart_domain q).symm

theorem pairCoords_preserves_planar :
    MeasurePreserving pairCoords slotVolume planarVolume := by
  have h : MeasurePreserving axesReindex
      (MeasureTheory.Measure.pi (fun _ : Fin 2 => (volume : MeasureTheory.Measure ℝ)))
      slotVolume :=
    measurePreserving_piCongrLeft (fun _ : Slot 1 0 => (volume : MeasureTheory.Measure ℝ)) axes
  exact (MeasurePreserving.symm axesReindex h).trans
    (measurePreserving_finTwoArrow (volume : MeasureTheory.Measure ℝ))

private theorem slotDomain_measurable : MeasurableSet slotDomain := by
  rw [← pairCoords_preimage]
  exact pairCoords.measurable literalDomain_measurable

private theorem openChart_coe_preserving :
    MeasurePreserving (Subtype.val : OpenChart ℝ 1 0 → Chart ℝ 1 0)
      actualOpenChartVolume (slotVolume.restrict slotDomain) :=
  ⟨measurable_subtype_coe, map_comap_subtype_coe slotDomain_measurable slotVolume⟩

theorem actual_pairs_preserving :
    MeasurePreserving (fun q : OpenChart ℝ 1 0 => pairCoords q.val)
      actualOpenChartVolume (planarVolume.restrict literalDomain) := by
  have h :=
    pairCoords_preserves_planar.restrict_preimage_emb pairCoords.measurableEmbedding literalDomain
  rw [pairCoords_preimage] at h
  exact h.comp openChart_coe_preserving

private theorem actual_pairs_embedding :
    MeasurableEmbedding (fun q : OpenChart ℝ 1 0 => pairCoords q.val) :=
  pairCoords.measurableEmbedding.comp (MeasurableEmbedding.subtype_coe slotDomain_measurable)

theorem actual_rows_read (q : OpenChart ℝ 1 0) :
    (graph.rows q.val).det = densityOnPairs (pairCoords q.val) := by
  rw [graph_det, pairCoords_apply, densityOnPairs]

/-- The equality of integrals transfers the actual graph rows, with their
signed determinant, along the actual slot measure and exact open domain. -/
theorem actual_rows_integral_eq :
    (∫ q : OpenChart ℝ 1 0, (graph.rows q.val).det ∂actualOpenChartVolume) =
      (∫ p in literalDomain, densityOnPairs p ∂planarVolume) := by
  simp only [actual_rows_read]
  exact actual_pairs_preserving.integral_comp actual_pairs_embedding densityOnPairs

theorem actual_rows_L1_and_zero :
    Integrable (fun q : OpenChart ℝ 1 0 => (graph.rows q.val).det) actualOpenChartVolume ∧
      (∫ q : OpenChart ℝ 1 0, (graph.rows q.val).det ∂actualOpenChartVolume) = 0 := by
  refine ⟨?_, actual_rows_integral_eq.trans literal_density_set_integral_zero.2⟩
  rw [show (fun q : OpenChart ℝ 1 0 => (graph.rows q.val).det) =
      densityOnPairs ∘ (fun q : OpenChart ℝ 1 0 => pairCoords q.val) from funext actual_rows_read]
  exact actual_pairs_preserving.integrable_comp_of_integrable
    literal_density_set_integral_zero.1

#print axioms pairCoords_apply
#print axioms pairCoords_preimage
#print axioms pairCoords_preserves_planar
#print axioms actual_pairs_preserving
#print axioms actual_rows_read
#print axioms actual_rows_integral_eq
#print axioms actual_rows_L1_and_zero
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial
end
