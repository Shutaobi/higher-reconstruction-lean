import HigherReconstruction.HHBarSmithPackExchange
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
/-! Collapse of a gather at the far end. Crucially the hypothesis
only holds *after* gathering the intervening word by exponent. -/
theorem gather_last (α : I →₀ ℕ) (f : List I → List I → U)
    (h : ∀ β r, r ≠ [] → collect β (fun m => f m r) = 0) :
    collect α (fun w => chop w f) = collect α (fun m => f m []) := by
  rw [gather_chop,Finset.sum_eq_single_of_mem (α,0)
    (Finset.mem_antidiagonal.mpr (by simp))]
  · simp only [start]
  rintro ⟨β,γ⟩ e ne
  have ng : γ ≠ 0 := by
    intro eq
    subst γ
    rw [Finset.mem_antidiagonal,add_zero] at e
    exact ne (Prod.ext e rfl)
  rw [collect_exchange]
  apply Finset.sum_eq_zero
  intro r hr
  exact h β r (fun g => ng ((mem_words.mp hr).symm.trans (by rw [g];rfl)))

theorem gather_head (α : I →₀ ℕ) (f : List I → List I → U)
    (h : ∀ β l, l ≠ [] → collect β (f l) = 0) :
    collect α (fun w => chop w f) = collect α (f []) := by
  rw [gather_chop,Finset.sum_eq_single_of_mem (0,α)
    (Finset.mem_antidiagonal.mpr (by simp))]
  · exact start _
  rintro ⟨β,γ⟩ e ne
  have ng : β ≠ 0 := by
    intro eq
    subst β
    rw [Finset.mem_antidiagonal,zero_add] at e
    exact ne (Prod.ext rfl e)
  apply Finset.sum_eq_zero
  intro l hl
  exact h γ l (fun g => ng ((mem_words.mp hl).symm.trans (by rw [g];rfl)))

theorem gather_center (α : I →₀ ℕ) (f : List I → List I → List I → U)
    (h : ∀ β l r, (l ≠ [] ∨ r ≠ []) → collect β (fun m => f l m r) = 0) :
    collect α (fun w => third w f) = collect α (fun m => f [] m []) := by
  have aux (l : List I) (β : I →₀ ℕ) :
      collect β (fun v => chop v (f l)) = collect β (fun m => f l m []) :=
    gather_last _ _ fun γ r e => h γ l r (.inr e)
  rw [show (fun w => third w f) = (fun w => chop w (fun l v => chop v (f l))) from rfl]
  rw [gather_head]
  · exact aux _ _
  · intro β l e
    rw [aux]
    exact h β _ _ (.inl e)

#print axioms gather_center
end Pack
end HigherReconstruction.Characteristic.Unfold.Smith
