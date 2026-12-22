import HigherReconstruction.DiagonalSection31ActualRealChartLebesgue31

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open Set MeasureTheory

/-- Exactly the predicate of the original normalized configuration chart. -/
def actualRealChartDomain31 (b n : ℕ) : Set (Chart ℝ b n) :=
  {x | (∀ i, 0 < (aerial x i).2) ∧ Function.Injective (aerial x) ∧
    StrictMono (fun j => x (.inr j))}

private theorem actualRealAerial_measurable31 (b n : ℕ) (i : Fin (b+1)) :
    Measurable (fun x : Chart ℝ b n => aerial x i) := by
  cases i using Fin.cases with
  | zero =>
    change Measurable (fun _ : Chart ℝ b n => ((0 : ℝ), (1 : ℝ)))
    exact measurable_const
  | succ i =>
    change Measurable (fun x : Chart ℝ b n => (x (.inl (i,false)), x (.inl (i,true))))
    exact (measurable_pi_apply (X := fun _ : Slot b n => ℝ) (.inl (i,false))).prodMk
      (measurable_pi_apply (X := fun _ : Slot b n => ℝ) (.inl (i,true)))

private theorem actualRealAerialPositive_measurable31 (b n : ℕ) :
    MeasurableSet {x : Chart ℝ b n | ∀ i, 0 < (aerial x i).2} := by
  have h : {x : Chart ℝ b n | ∀ i, 0 < (aerial x i).2} =
      ⋂ i : Fin (b+1), {x : Chart ℝ b n | 0 < (aerial x i).2} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
  rw [h]
  exact MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const (measurable_snd.comp (actualRealAerial_measurable31 b n i))

private theorem actualRealAerialDistinct_measurable31 (b n : ℕ) :
    MeasurableSet {x : Chart ℝ b n | Function.Injective (aerial x)} := by
  classical
  let S : Fin (b+1) × Fin (b+1) → Set (Chart ℝ b n) := fun ij =>
    if ij.1 = ij.2 then Set.univ else {x | aerial x ij.1 ≠ aerial x ij.2}
  have h : (⋂ ij, S ij) = {x : Chart ℝ b n | Function.Injective (aerial x)} := by
    ext x
    rw [Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · intro hx i j he
      by_contra hn
      have hne := hx (i,j)
      simp only [S, if_neg hn, Set.mem_setOf_eq] at hne
      exact hne he
    · intro hx ij
      by_cases e : ij.1 = ij.2
      · simp only [S, if_pos e, Set.mem_univ]
      · simp only [S, if_neg e, Set.mem_setOf_eq]
        exact fun he => e (hx he)
  rw [← h]
  apply MeasurableSet.iInter
  intro ij
  by_cases e : ij.1 = ij.2
  · simp only [S, if_pos e, MeasurableSet.univ]
  · simpa only [S, if_neg e] using
      (measurableSet_eq_fun (actualRealAerial_measurable31 b n ij.1)
        (actualRealAerial_measurable31 b n ij.2)).compl

private theorem actualRealGroundOrder_measurable31 (b n : ℕ) :
    MeasurableSet {x : Chart ℝ b n | StrictMono (fun j => x (.inr j))} := by
  classical
  let S : Fin n × Fin n → Set (Chart ℝ b n) := fun ij =>
    if ij.1 < ij.2 then {x | x (.inr ij.1) < x (.inr ij.2)} else Set.univ
  have h : (⋂ ij, S ij) = {x : Chart ℝ b n | StrictMono (fun j => x (.inr j))} := by
    ext x
    rw [Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · intro hx i j hij
      simpa only [S, if_pos hij, Set.mem_setOf_eq] using hx (i,j)
    · intro hx ij
      by_cases hij : ij.1 < ij.2
      · simpa only [S, if_pos hij, Set.mem_setOf_eq] using hx hij
      · simp only [S, if_neg hij, Set.mem_univ]
  rw [← h]
  apply MeasurableSet.iInter
  intro ij
  by_cases hij : ij.1 < ij.2
  · simpa only [S, if_pos hij] using
      (measurableSet_lt (measurable_pi_apply (X := fun _ : Slot b n => ℝ) (.inr ij.1))
        (measurable_pi_apply (X := fun _ : Slot b n => ℝ) (.inr ij.2)))
  · simp only [S, if_neg hij, MeasurableSet.univ]

theorem actualRealChartDomain_measurable31 (b n : ℕ) :
    MeasurableSet (actualRealChartDomain31 b n) :=
  (actualRealAerialPositive_measurable31 b n).inter
    ((actualRealAerialDistinct_measurable31 b n).inter (actualRealGroundOrder_measurable31 b n))

theorem actualRealChartIntegral_eq_setIntegral31 (b n : ℕ) (f : Chart ℝ b n → ℝ) :
    actualRealChartIntegral31 b n (fun x => f x.val) =
      ∫ x in actualRealChartDomain31 b n, f x ∂(actualRealSlotVolume31 b n) :=
  integral_subtype_comap (actualRealChartDomain_measurable31 b n) f

#print axioms actualRealChartDomain_measurable31
#print axioms actualRealChartIntegral_eq_setIntegral31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
