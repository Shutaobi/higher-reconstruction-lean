import D5ActualSameOriginalAffineEndBaseLinear
import D5ActualSameOriginalAffineEndNaturalityTwoDenoms

/-! Read the End comparison and its face on the *named* opens of
the actual atlas. Equality of open subschemes changes no scalar
map, restriction morphism, or module. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {V₁ V₂ : Y.Modules}
variable {B : Type u} [CommRing B]

theorem actualSameOriginalAffineEndBaseLinearOnOpen_face
    (a : B →+* chartRing (⊤ : Y.Opens))
    (η₁ : NativeActualRelativeSectionUnit g U V₁) (η₂ : NativeActualRelativeSectionUnit g U V₂)
    {W V : X.Opens} (h : V ≤ W)
    (hW₁ : η₁.IsActualAffineBaseChange W) (hW₂ : η₂.IsActualAffineBaseChange W)
    (hV₁ : η₁.IsActualAffineBaseChange V) (hV₂ : η₂.IsActualAffineBaseChange V)
    {L J : Y.Opens} (sameL : g ⁻¹ᵁ W = L) (sameJ : g ⁻¹ᵁ V = J) (h' : J ≤ L)
    (S₁ S₂ : Submonoid (Y.presheaf.obj (op L)))
    (rLoc : NativeActualRingLocalizes L J h' S₂)
    (mLoc : NativeActualModuleLocalizes L J h' V₂ S₂)
    (a₁ : NativeActualEndLocalization L J h' V₁ S₁)
    (a₂ : NativeActualEndLocalization L J h' V₂ S₂)
    (f : NativeActualEndOnOpen V₁ L) :
    a₂.map (actualSameOriginalAffineEndBaseLinearOnOpen a W η₁ η₂ hW₁ hW₂ sameL f) =
      actualSameOriginalAffineEndBaseLinearOnOpen a V η₁ η₂ hV₁ hV₂ sameJ (a₁.map f) := by
  subst L
  subst J
  rw [actualSameOriginalAffineEndBaseLinearOnOpen_rfl, actualSameOriginalAffineEndBaseLinearOnOpen_rfl]
  exact (actualSameOriginalAffineEndRingEquiv_natural_of_two_denominators η₁ η₂ h h'
    hW₁ hW₂ hV₁ hV₂ S₁ S₂ rLoc mLoc a₁ a₂ f).symm

#print axioms actualSameOriginalAffineEndBaseLinearOnOpen_face
end HigherReconstruction.D5ActualAffine
end
