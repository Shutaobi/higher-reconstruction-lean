import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! A section which presents the entire inverse of a specified
open before base change still presents the entire inverse after
base change. The conclusion is a cartesian square with the
identity along that very open, not merely a section. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open CategoryTheory CategoryTheory.Limits
universe u v
variable {C : Type u} [Category.{v} C]
variable {X₀ X₂ S₀ S₂ U₀ U₂ : C}
variable {p₀ : X₀ ⟶ S₀} {p₂ : X₂ ⟶ S₂} {g : X₂ ⟶ X₀} {f : S₂ ⟶ S₀}
variable {d₀ : U₀ ⟶ S₀} {d₂ : U₂ ⟶ S₂} {k : U₂ ⟶ U₀}

theorem nativeActualPullback_fullSection_afterBaseChange
    (top : IsPullback g p₂ p₀ f)
    (s₀ : U₀ ⟶ X₀) (onOld : IsPullback s₀ (𝟙 U₀) p₀ d₀)
    (read : k ≫ d₀ = d₂ ≫ f) :
    ∃ s₂ : U₂ ⟶ X₂, s₂ ≫ g = k ≫ s₀ ∧
      IsPullback s₂ (𝟙 U₂) p₂ d₂ := by
  have sec : s₀ ≫ p₀ = d₀ := onOld.w.trans (Category.id_comp _)
  have onNew : (k ≫ s₀) ≫ p₀ = d₂ ≫ f := by
    rw [Category.assoc, sec, read]
  let s₂ := top.lift (k ≫ s₀) d₂ onNew
  have first : s₂ ≫ g = k ≫ s₀ := top.lift_fst _ _ _
  have second : s₂ ≫ p₂ = d₂ := top.lift_snd _ _ _
  have w : s₂ ≫ p₂ = 𝟙 U₂ ≫ d₂ := second.trans (Category.id_comp _).symm
  refine ⟨s₂, first, ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun t => t.snd) ?_ ?_ ?_⟩⟩⟩
  · intro t
    have c : (t.fst ≫ g) ≫ p₀ = (t.snd ≫ k) ≫ d₀ := by
      rw [Category.assoc, top.w, ← Category.assoc, t.condition, Category.assoc, ← read,
        Category.assoc]
    let z := onOld.lift (t.fst ≫ g) (t.snd ≫ k) c
    have zs : z ≫ s₀ = t.fst ≫ g := onOld.lift_fst _ _ _
    have zi : z ≫ 𝟙 U₀ = t.snd ≫ k := onOld.lift_snd _ _ _
    have oldRead : t.snd ≫ k = z := zi.symm.trans (Category.comp_id _)
    apply top.hom_ext
    · rw [Category.assoc, first, ← Category.assoc, oldRead]
      exact zs
    · rw [Category.assoc, second]
      exact t.condition.symm
  · intro t
    exact Category.comp_id t.snd
  · intro t m _ hm
    exact (Category.comp_id m).symm.trans hm

#print axioms nativeActualPullback_fullSection_afterBaseChange
end HigherReconstruction.D5ActualAffine
end
