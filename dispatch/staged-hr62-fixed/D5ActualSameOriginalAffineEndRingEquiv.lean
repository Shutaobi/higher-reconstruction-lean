import D5ActualSameOriginalAffineMarkedComparison

/-! Conjugation by the unique affine comparison of the same fixed
old sheaf. The endomorphism corresponding to the original free
vertex is carried as an element of the actual endomorphism ring. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {V₁ V₂ : Y.Modules}
variable (W : X.Opens)
variable (η₁ : NativeActualRelativeSectionUnit g U V₁) (η₂ : NativeActualRelativeSectionUnit g U V₂)
variable (h₁ : η₁.IsActualAffineBaseChange W) (h₂ : η₂.IsActualAffineBaseChange W)

def actualSameOriginalAffineEndRingEquiv :
    Module.End (nativeActualPullbackRing g W) (chartSections (g ⁻¹ᵁ W) V₁) ≃+*
      Module.End (nativeActualPullbackRing g W) (chartSections (g ⁻¹ᵁ W) V₂) :=
  (actualSameOriginalAffinePullbackIso W η₁ η₂ h₁ h₂).conjRingEquiv

theorem actualSameOriginalAffineEndRingEquiv_apply
    (f : Module.End (nativeActualPullbackRing g W) (chartSections (g ⁻¹ᵁ W) V₁))
    (y : chartSections (g ⁻¹ᵁ W) V₂) :
    actualSameOriginalAffineEndRingEquiv W η₁ η₂ h₁ h₂ f y =
      actualSameOriginalAffinePullbackIso W η₁ η₂ h₁ h₂
        (f ((actualSameOriginalAffinePullbackIso W η₁ η₂ h₁ h₂).symm y)) :=
  rfl

theorem actualSameOriginalAffineEndRingEquiv_retains_projector
    (j : nativeStructureModule X ⟶ U) (p : U ⟶ nativeStructureModule X) :
    actualSameOriginalAffineEndRingEquiv W η₁ η₂ h₁ h₂ (actualPullbackOldAffineMark W j p η₁ h₁) =
      actualPullbackOldAffineMark W j p η₂ h₂ := by
  apply LinearMap.ext
  intro y
  let e := actualSameOriginalAffinePullbackIso W η₁ η₂ h₁ h₂
  have hl := LinearMap.congr_fun
    (actualSameOriginalAffinePullbackIso_retains_projector W j p η₁ η₂ h₁ h₂) (e.symm y)
  change e (actualPullbackOldAffineMark W j p η₁ h₁ (e.symm y)) =
    actualPullbackOldAffineMark W j p η₂ h₂ (e (e.symm y)) at hl
  rw [e.apply_symm_apply] at hl
  exact hl

#print axioms actualSameOriginalAffineEndRingEquiv_apply
#print axioms actualSameOriginalAffineEndRingEquiv_retains_projector
end HigherReconstruction.D5ActualAffine
end
