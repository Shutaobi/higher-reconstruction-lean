import HigherReconstruction.DiagonalSection31ActualRealChartDomain31
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Hausdorff

/-! Genuine openness of the original first-aerial CF normalization
domain. The fixed first point is still i. All aerial coordinates,
pair distinctness, and ordered real labels are the literal chart
conditions; no substitute chart or compactness is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped Topology

theorem cf31ActualRealAerial_continuous31 (b n : ℕ) (i : Fin (b+1)) :
    Continuous (fun x : Chart ℝ b n => aerial x i) := by
  cases i using Fin.cases with
  | zero =>
    change Continuous (fun _ : Chart ℝ b n => ((0 : ℝ),(1 : ℝ)))
    exact continuous_const
  | succ i =>
    change Continuous (fun x : Chart ℝ b n => (x (.inl (i,false)), x (.inl (i,true))))
    exact (continuous_apply (A := fun _ : Slot b n => ℝ) (.inl (i,false))).prodMk
      (continuous_apply (A := fun _ : Slot b n => ℝ) (.inl (i,true)))

theorem cf31ActualRealChartDomain_isOpen31 (b n : ℕ) :
    IsOpen (actualRealChartDomain31 b n) := by
  classical
  let H (i : Fin (b+1)) : Set (Chart ℝ b n) := {x | 0 < (aerial x i).2}
  let A (d : Fin (b+1) × Fin (b+1)) : Set (Chart ℝ b n) :=
    if d.1 = d.2 then Set.univ else {x | aerial x d.1 ≠ aerial x d.2}
  let R (d : Fin n × Fin n) : Set (Chart ℝ b n) :=
    if d.1 < d.2 then {x | x (.inr d.1) < x (.inr d.2)} else Set.univ
  have hH (i : Fin (b+1)) : IsOpen (H i) :=
    isOpen_lt continuous_const (continuous_snd.comp (cf31ActualRealAerial_continuous31 b n i))
  have hA (d : Fin (b+1) × Fin (b+1)) : IsOpen (A d) := by
    by_cases e : d.1 = d.2
    · simpa only [A,if_pos e] using (isOpen_univ : IsOpen (Set.univ : Set (Chart ℝ b n)))
    · simpa only [A,if_neg e] using
        (isOpen_ne_fun (cf31ActualRealAerial_continuous31 b n d.1)
          (cf31ActualRealAerial_continuous31 b n d.2))
  have hR (d : Fin n × Fin n) : IsOpen (R d) := by
    by_cases e : d.1 < d.2
    · simpa only [R,if_pos e] using
        (isOpen_lt (continuous_apply (A := fun _ : Slot b n => ℝ) (.inr d.1))
          (continuous_apply (A := fun _ : Slot b n => ℝ) (.inr d.2)))
    · simpa only [R,if_neg e] using (isOpen_univ : IsOpen (Set.univ : Set (Chart ℝ b n)))
  have e : actualRealChartDomain31 b n = (⋂ i,H i) ∩ ((⋂ d,A d) ∩ (⋂ d,R d)) := by
    ext x
    change ((∀ i, 0 < (aerial x i).2) ∧ Function.Injective (aerial x) ∧
      StrictMono (fun j : Fin n => x (.inr j))) ↔
      x ∈ (⋂ i,H i) ∩ ((⋂ d,A d) ∩ (⋂ d,R d))
    simp only [Set.mem_inter_iff,Set.mem_iInter]
    constructor
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨h₁,?_,?_⟩
      · intro d
        by_cases e : d.1 = d.2
        · simp only [A,if_pos e,Set.mem_univ]
        · simp only [A,if_neg e,Set.mem_setOf_eq]
          exact fun q => e (h₂ q)
      · intro d
        by_cases e : d.1 < d.2
        · simp only [R,if_pos e,Set.mem_setOf_eq]
          exact h₃ e
        · simp only [R,if_neg e,Set.mem_univ]
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨h₁,?_,?_⟩
      · intro i j eq
        by_contra neq
        have h := h₂ (i,j)
        have hn : (i,j).1 ≠ (i,j).2 := neq
        simp only [A,if_neg hn,Set.mem_setOf_eq] at h
        exact h eq
      · intro i j q
        have h := h₃ (i,j)
        have hlt : (i,j).1 < (i,j).2 := q
        simpa only [R,if_pos hlt,Set.mem_setOf_eq] using h
  rw [e]
  exact (isOpen_iInter_of_finite hH).inter
    ((isOpen_iInter_of_finite hA).inter (isOpen_iInter_of_finite hR))

theorem cf31ActualRealOpenChart_val_eventually31 {b n : ℕ} (x : OpenChart ℝ b n) :
    ∀ᶠ z : Chart ℝ b n in 𝓝 x.val, ∃ y : OpenChart ℝ b n, y.val = z := by
  have hx : x.val ∈ actualRealChartDomain31 b n := x.property
  filter_upwards [(cf31ActualRealChartDomain_isOpen31 b n).mem_nhds hx] with z hz
  exact ⟨⟨z,hz⟩,rfl⟩

#print axioms cf31ActualRealAerial_continuous31
#print axioms cf31ActualRealChartDomain_isOpen31
#print axioms cf31ActualRealOpenChart_val_eventually31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
