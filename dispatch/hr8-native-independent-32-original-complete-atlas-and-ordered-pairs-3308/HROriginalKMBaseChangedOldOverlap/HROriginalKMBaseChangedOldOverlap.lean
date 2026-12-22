import HROriginalKMLocalPullbackToGlobal

/-! On genuinely base-changed schemes, two actual affine charts
intersect in the base change of their literal old overlap. Both
old projections are forced by the two given native pullbacks. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMBaseChangedOldOverlap
universe u
section Actual
variable {A₁ A₂ O₁ O₂ P V U : Scheme.{u}}
variable {a₁ : A₁ ⟶ U} {a₂ : A₂ ⟶ U} {c₁ : A₁ ⟶ O₁} {c₂ : A₂ ⟶ O₂}
variable {g : U ⟶ V} {i₁ : O₁ ⟶ V} {i₂ : O₂ ⟶ V}
variable {o₁ : P ⟶ O₁} {o₂ : P ⟶ O₂}
variable (h₁ : IsPullback a₁ c₁ g i₁) (h₂ : IsPullback a₂ c₂ g i₂)
variable (h₀ : IsPullback o₁ o₂ i₁ i₂) [HasPullback c₁ o₁]

abbrev ActualBaseChangedOverlap : Scheme.{u} := pullback c₁ o₁

include h₁ h₀ in
private theorem baseChangedOldOverlap_right_commutes :
    (pullback.fst c₁ o₁ ≫ a₁) ≫ g = (pullback.snd c₁ o₁ ≫ o₂) ≫ i₂ := by
  rw [Category.assoc, h₁.w, ← Category.assoc, pullback.condition, Category.assoc, h₀.w, Category.assoc]

def actualBaseChangedOverlapRight : ActualBaseChangedOverlap (c₁ := c₁) (o₁ := o₁) ⟶ A₂ :=
  h₂.lift (pullback.fst c₁ o₁ ≫ a₁) (pullback.snd c₁ o₁ ≫ o₂)
    (baseChangedOldOverlap_right_commutes h₁ h₀)

theorem actualBaseChangedOverlap_right_reads_ambient :
    actualBaseChangedOverlapRight h₁ h₂ h₀ ≫ a₂ = pullback.fst c₁ o₁ ≫ a₁ := h₂.lift_fst _ _ _

theorem actualBaseChangedOverlap_right_reads_old :
    actualBaseChangedOverlapRight h₁ h₂ h₀ ≫ c₂ = pullback.snd c₁ o₁ ≫ o₂ := h₂.lift_snd _ _ _

theorem actualBaseChangedOverlap_isPullback :
    IsPullback (pullback.fst c₁ o₁) (actualBaseChangedOverlapRight h₁ h₂ h₀) a₁ a₂ := by
  let q := actualBaseChangedOverlapRight h₁ h₂ h₀
  let m (D : PullbackCone a₁ a₂) : D.pt ⟶ P :=
    h₀.lift (D.fst ≫ c₁) (D.snd ≫ c₂) (by
      rw [Category.assoc, Category.assoc, ← h₁.w, ← h₂.w,
        ← Category.assoc, ← Category.assoc, D.condition])
  have ml (D : PullbackCone a₁ a₂) : m D ≫ o₁ = D.fst ≫ c₁ := h₀.lift_fst _ _ _
  have mr (D : PullbackCone a₁ a₂) : m D ≫ o₂ = D.snd ≫ c₂ := h₀.lift_snd _ _ _
  let z (D : PullbackCone a₁ a₂) : D.pt ⟶ ActualBaseChangedOverlap (c₁ := c₁) (o₁ := o₁) :=
    pullback.lift D.fst (m D) (ml D).symm
  have zl (D : PullbackCone a₁ a₂) : z D ≫ pullback.fst c₁ o₁ = D.fst := pullback.lift_fst _ _ _
  have zr (D : PullbackCone a₁ a₂) : z D ≫ pullback.snd c₁ o₁ = m D := pullback.lift_snd _ _ _
  have w : pullback.fst c₁ o₁ ≫ a₁ = q ≫ a₂ := (actualBaseChangedOverlap_right_reads_ambient h₁ h₂ h₀).symm
  refine ⟨⟨w⟩, ⟨?_⟩⟩
  refine PullbackCone.IsLimit.mk w z zl ?_ ?_
  · intro D
    apply h₂.hom_ext
    · rw [Category.assoc, actualBaseChangedOverlap_right_reads_ambient, ← Category.assoc, zl, D.condition]
    · rw [Category.assoc, actualBaseChangedOverlap_right_reads_old, ← Category.assoc, zr, mr]
  · intro D e hl hr
    apply pullback.hom_ext
    · rw [hl, zl]
    · rw [zr]
      apply h₀.hom_ext
      · rw [Category.assoc, ← pullback.condition, ← Category.assoc, hl, ml]
      · rw [Category.assoc, ← actualBaseChangedOverlap_right_reads_old h₁ h₂ h₀, ← Category.assoc, hr, mr]

#print axioms actualBaseChangedOverlap_right_reads_ambient
#print axioms actualBaseChangedOverlap_right_reads_old
#print axioms actualBaseChangedOverlap_isPullback
end Actual
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMBaseChangedOldOverlap
