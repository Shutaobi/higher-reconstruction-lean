import HigherReconstruction.DiagonalAngularStarRealTwoOrdered

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealTwo
open MeasureTheory

def pairCoordinates (z : ℝ × ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then z.1 else z.2

private theorem pairCoordinates_mono {z : ℝ × ℝ} (h : z ∈ lower) :
    StrictMono (pairCoordinates z) := by
  intro i j hij
  have hi : i = 0 := by omega
  have hj : j = 1 := by omega
  change z.1 < z.2 at h
  simpa [pairCoordinates, hi, hj] using h

def pairPoint (z : ℝ × ℝ) (h : z ∈ lower) : OpenChart ℝ 0 2 :=
  (orderedEquiv (K := ℝ) zero_lt_one 2).symm ⟨pairCoordinates z, pairCoordinates_mono h⟩

theorem pairPoint_project (z : ℝ × ℝ) (h : z ∈ lower) :
    project (pairPoint z h) = pairCoordinates z :=
  congrArg Subtype.val ((orderedEquiv (K := ℝ) zero_lt_one 2).apply_symm_apply
    ⟨pairCoordinates z, pairCoordinates_mono h⟩)

def chartPair (x : OpenChart ℝ 0 2) : ℝ × ℝ := (project x 0, project x 1)

theorem chartPair_mem_lower (x : OpenChart ℝ 0 2) : chartPair x ∈ lower :=
  x.property.2.2 (by decide : (0 : Fin 2) < 1)

theorem pairPoint_chartPair (x : OpenChart ℝ 0 2) :
    pairPoint (chartPair x) (chartPair_mem_lower x) = x := by
  apply (orderedEquiv (K := ℝ) zero_lt_one 2).injective
  apply Subtype.ext
  change project (pairPoint (chartPair x) (chartPair_mem_lower x)) = project x
  rw [pairPoint_project]
  funext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> simp [pairCoordinates, chartPair]

theorem chartPair_pairPoint (z : ℝ × ℝ) (h : z ∈ lower) :
    chartPair (pairPoint z h) = z := by
  unfold chartPair
  rw [pairPoint_project]
  simp [pairCoordinates]

/-- Zero extension from the strictly increasing actual chart, in product Lebesgue coordinates. -/
def chartPullback (f : OpenChart ℝ 0 2 → ℝ) (z : ℝ × ℝ) : ℝ := by
  classical
  exact if h : z ∈ lower then f (pairPoint z h) else 0

def orderedChartIntegral (f : OpenChart ℝ 0 2 → ℝ) : ℝ :=
  ∫ z, chartPullback f z ∂pairVolume

theorem orderedChart_kernel :
    orderedChartIntegral (fun x => kernel (project x)) = ∫ z, lowerKernel z ∂pairVolume := by
  unfold orderedChartIntegral
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    by_cases hz : z ∈ lower <;>
      simp [chartPullback, lowerKernel, hz, pairPoint_project, kernel, Fin.prod_univ_two,
        pairCoordinates, pairKernel]

def orderedTwoVolume : HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Measure ℝ ℝ 0 2 where
  integrate f := orderedChartIntegral f / (2 * Real.pi) ^ 2
  zero := by
    change orderedChartIntegral 0 / (2 * Real.pi) ^ 2 = 0
    have h : chartPullback (0 : OpenChart ℝ 0 2 → ℝ) = (fun _ : ℝ × ℝ => (0 : ℝ)) := by
      funext z
      by_cases hz : z ∈ lower <;> simp [chartPullback, hz]
    rw [orderedChartIntegral, h, MeasureTheory.integral_zero, zero_div]
  scalar := RingHom.id ℝ

/-- One aerial point and two ordered ground coordinates: the actual weight is 1/2. -/
theorem two_graph_weight : orderedTwoVolume.weight (graph 2) = (2 : ℝ)⁻¹ := by
  rw [Star.weight]
  change orderedChartIntegral (fun x => kernel (project x)) / (2 * Real.pi) ^ 2 = _
  rw [orderedChart_kernel]
  exact lower_normalized

#print axioms pairPoint_chartPair
#print axioms chartPair_pairPoint
#print axioms orderedChart_kernel
#print axioms two_graph_weight
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealTwo
end
