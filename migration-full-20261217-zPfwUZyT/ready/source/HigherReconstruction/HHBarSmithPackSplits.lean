import HigherReconstruction.HHBarSmithPackIndex
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold.Smith
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open MvPowerSeries
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {k A B I U V W : Type*} [Fintype I] [DecidableEq I]
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W]
    {α β : I →₀ ℕ}
namespace Pack
/-! Splitting a noncommutative word and then gathering its commutative
weight is the Cauchy product. This includes the two empty end splittings. -/
theorem gather (α : I →₀ ℕ) (f : List I → List I → U) :
    collect α (fun w => ((splits w).map (fun p => f p.1 p.2)).sum) =
    ∑ d ∈ Finset.antidiagonal α, collect d.1 (fun l => collect d.2 (f l)) := by
  simp only [collect,← List.sum_toFinset _ (splits_nodup _),← Finset.sum_product']
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨(wt x.2.1,wt x.2.2),x.2⟩)
    (fun x _ => ⟨x.2.1 ++ x.2.2,x.2⟩) ?_ ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨w,l,r⟩ h
    simp only [Finset.mem_sigma,List.mem_toFinset,mem_splits,mem_words] at h
    simp only [Finset.mem_sigma,Finset.mem_product,mem_words,Finset.mem_antidiagonal]
    exact ⟨by rw [← wt_append,h.2,h.1],trivial,trivial⟩
  · rintro ⟨⟨p,q⟩,l,r⟩ h
    simp only [Finset.mem_sigma,Finset.mem_product,mem_words,Finset.mem_antidiagonal] at h
    simp only [Finset.mem_sigma,List.mem_toFinset,mem_splits,mem_words]
    exact ⟨by rw [wt_append,h.2.1,h.2.2,h.1],trivial⟩
  · rintro ⟨w,l,r⟩ h
    simp only [Finset.mem_sigma,List.mem_toFinset,mem_splits] at h
    obtain ⟨_,rfl⟩ := h
    rfl
  · rintro ⟨⟨p,q⟩,l,r⟩ h
    simp only [Finset.mem_sigma,Finset.mem_product,mem_words] at h
    obtain ⟨_,rfl,rfl⟩ := h
    rfl

#print axioms gather
end Pack
end HigherReconstruction.Characteristic.Unfold.Smith
