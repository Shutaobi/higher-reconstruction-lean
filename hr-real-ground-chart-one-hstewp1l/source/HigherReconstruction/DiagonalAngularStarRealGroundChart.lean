import HigherReconstruction.DiagonalAngularStarRealGroundChamber

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealGround
open MeasureTheory

def slotVolume (n : ℕ) : MeasureTheory.Measure (Chart ℝ 0 n) :=
  MeasureTheory.Measure.pi (fun _ : Slot 0 n => (volume : MeasureTheory.Measure ℝ))

def chartDomain (n : ℕ) : Set (Chart ℝ 0 n) :=
  {x | (∀ i, 0 < (aerial x i).2) ∧ Function.Injective (aerial x) ∧
    StrictMono (fun j => x (.inr j))}

def chartVolume (n : ℕ) : MeasureTheory.Measure (OpenChart ℝ 0 n) :=
  MeasureTheory.Measure.comap (Subtype.val : OpenChart ℝ 0 n → Chart ℝ 0 n) (slotVolume n)

def slotRead (n : ℕ) : (Chart ℝ 0 n) ≃ᵐ (Fin n → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) (down n)

theorem slotRead_apply (n : ℕ) (x : Chart ℝ 0 n) (j : Fin n) :
    slotRead n x j = x (.inr j) :=
  MeasurableEquiv.piCongrLeft_apply_apply (down n) (β := fun _ : Fin n => ℝ) x (.inr j)

theorem slotRead_measurePreserving (n : ℕ) :
    MeasurePreserving (slotRead n) (slotVolume n) (groundProduct n) :=
  measurePreserving_piCongrLeft (fun _ : Fin n => (volume : MeasureTheory.Measure ℝ)) (down n)

theorem ordered_chart_readback (n : ℕ) (x : OpenChart ℝ 0 n) :
    (orderedEquiv (K := ℝ) zero_lt_one n x).val = slotRead n x.val :=
  funext fun j => (slotRead_apply n x.val j).symm

private theorem chartDomain_iff (n : ℕ) (x : Chart ℝ 0 n) :
    x ∈ chartDomain n ↔ StrictMono (slotRead n x) := by
  have h : slotRead n x = fun j : Fin n => x (.inr j) := funext (slotRead_apply n x)
  rw [h]
  change ((∀ i, 0 < (aerial x i).2) ∧ Function.Injective (aerial x) ∧
    StrictMono (fun j => x (.inr j))) ↔ StrictMono (fun j => x (.inr j))
  constructor
  · exact fun hx => hx.2.2
  · intro hx
    refine ⟨?_, ?_, hx⟩
    · intro i
      have e : i = 0 := by omega
      subst i
      exact zero_lt_one
    · intro i j _
      omega

theorem measurableSet_chartDomain (n : ℕ) : MeasurableSet (chartDomain n) := by
  have e : chartDomain n = (slotRead n) ⁻¹' {y : Fin n → ℝ | StrictMono y} :=
    Set.ext fun x => chartDomain_iff n x
  rw [e]
  exact (slotRead n).measurable (measurableSet_strictChamber n)

private theorem chartIndicator_readback (n : ℕ) (x : Chart ℝ 0 n) :
    (chartDomain n).indicator (fun z => kernel (slotRead n z)) x =
      chamber (slotRead n x) := by
  by_cases hx : StrictMono (slotRead n x)
  · have hm : x ∈ chartDomain n := (chartDomain_iff n x).2 hx
    rw [Set.indicator_of_mem hm, chamber, if_pos hx]
  · have hm : x ∉ chartDomain n := fun h => hx ((chartDomain_iff n x).1 h)
    rw [Set.indicator_of_notMem hm, chamber, if_neg hx]

theorem ground_chart_restriction (n : ℕ) :
    (∫ y : Fin n → ℝ, chamber y ∂(groundProduct n)) =
      ∫ x : OpenChart ℝ 0 n, kernel ((orderedEquiv (K := ℝ) zero_lt_one n x).val)
        ∂(chartVolume n) := by
  symm
  calc
    _ = ∫ x : OpenChart ℝ 0 n, kernel (slotRead n x.val) ∂(chartVolume n) := by
      simp only [ordered_chart_readback]
    _ = ∫ z in chartDomain n, kernel (slotRead n z) ∂(slotVolume n) :=
      integral_subtype_comap (measurableSet_chartDomain n) (fun z => kernel (slotRead n z))
    _ = ∫ z, (chartDomain n).indicator (fun w => kernel (slotRead n w)) z ∂(slotVolume n) :=
      (integral_indicator (measurableSet_chartDomain n)).symm
    _ = ∫ z, chamber (slotRead n z) ∂(slotVolume n) :=
      integral_congr_ae (Filter.Eventually.of_forall (chartIndicator_readback n))
    _ = _ := (slotRead_measurePreserving n).integral_comp' (fun y : Fin n → ℝ => chamber y)

theorem ground_chart_graph_integral (n : ℕ) :
    (∫ x : OpenChart ℝ 0 n, ((graph n).rows x.val).det ∂(chartVolume n)) =
      ∫ y : Fin n → ℝ, chamber y ∂(groundProduct n) := by
  calc
    _ = ∫ x : OpenChart ℝ 0 n, kernel ((orderedEquiv (K := ℝ) zero_lt_one n x).val)
        ∂(chartVolume n) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => determinant x.val)
    _ = _ := (ground_chart_restriction n).symm

#print axioms slotRead_measurePreserving
#print axioms ordered_chart_readback
#print axioms measurableSet_chartDomain
#print axioms ground_chart_restriction
#print axioms ground_chart_graph_integral
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealGround
end
