import D5ActualRelativeAffineOriginalEndRing
import D5ActualRelativeAffineUnitAlongComposite

/-! The action of every original endomorphism is functorial for
the two actual affine pullback units. Hence the old marks and
arrows computed by successively pulling them back are exactly
those produced by the already verified composite unit. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y Z : Scheme.{u}} {g : Y ⟶ X} {h : Z ⟶ Y}
variable {U : X.Modules} {V : Y.Modules} {T : Z.Modules}

theorem originalEndOnAffine_alongComposite
    (η : NativeActualRelativeSectionUnit g U V) (θ : NativeActualRelativeSectionUnit h V T)
    (W : X.Opens) (h₁ : η.IsActualAffineBaseChange W) (h₂ : θ.IsActualAffineBaseChange (g ⁻¹ᵁ W))
    (f : Module.End (X.presheaf.obj (op W)) (chartSections W U)) :
    (η.alongComposite θ).originalEndOnAffine W (η.alongComposite_isActualAffineBaseChange θ W h₁ h₂) f =
      θ.originalEndOnAffine (g ⁻¹ᵁ W) h₂ (η.originalEndOnAffine W h₁ f) := by
  apply Eq.symm
  refine (η.alongComposite θ).originalEndOnAffine_unique W
    (η.alongComposite_isActualAffineBaseChange θ W h₁ h₂) f _ (fun x => ?_)
  rw [η.alongComposite_reads θ W x, η.alongComposite_reads θ W (f x),
    θ.originalEndOnAffine_reads, η.originalEndOnAffine_reads]

theorem originalEndRingOnAffine_alongComposite
    (η : NativeActualRelativeSectionUnit g U V) (θ : NativeActualRelativeSectionUnit h V T)
    (W : X.Opens) (h₁ : η.IsActualAffineBaseChange W) (h₂ : θ.IsActualAffineBaseChange (g ⁻¹ᵁ W)) :
    (η.alongComposite θ).originalEndRingOnAffine W (η.alongComposite_isActualAffineBaseChange θ W h₁ h₂) =
      (θ.originalEndRingOnAffine (g ⁻¹ᵁ W) h₂).comp (η.originalEndRingOnAffine W h₁) := by
  apply RingHom.ext
  exact η.originalEndOnAffine_alongComposite θ W h₁ h₂

#print axioms originalEndOnAffine_alongComposite
#print axioms originalEndRingOnAffine_alongComposite
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
