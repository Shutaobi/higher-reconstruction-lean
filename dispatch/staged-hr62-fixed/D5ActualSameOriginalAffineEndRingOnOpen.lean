import D5ActualSameOriginalAffineEndBaseLinear

/-! The literal open equality transports the actual ring isomorphism
underlying the fixed old End comparison. A different algebra or
different ordering is not introduced in the degree-zero glued map. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {V₁ V₂ : Y.Modules}
variable (W : X.Opens)
variable (η₁ : NativeActualRelativeSectionUnit g U V₁) (η₂ : NativeActualRelativeSectionUnit g U V₂)
variable (h₁ : η₁.IsActualAffineBaseChange W) (h₂ : η₂.IsActualAffineBaseChange W)
variable {L : Y.Opens} (same : g ⁻¹ᵁ W = L)

def actualSameOriginalAffineEndRingEquivOnOpen :
    NativeActualEndOnOpen V₁ L ≃+* NativeActualEndOnOpen V₂ L := by
  subst L
  exact actualSameOriginalAffineEndRingEquiv W η₁ η₂ h₁ h₂

theorem actualSameOriginalAffineEndBaseLinearOnOpen_ringReads {B : Type u} [CommRing B]
    (a : B →+* chartRing (⊤ : Y.Opens)) (f : NativeActualEndOnOpen V₁ L) :
    actualSameOriginalAffineEndBaseLinearOnOpen a W η₁ η₂ h₁ h₂ same f =
      actualSameOriginalAffineEndRingEquivOnOpen W η₁ η₂ h₁ h₂ same f := by
  subst L
  rfl

#print axioms actualSameOriginalAffineEndRingEquivOnOpen
#print axioms actualSameOriginalAffineEndBaseLinearOnOpen_ringReads
end HigherReconstruction.D5ActualAffine
end
