import D5ActualSameOriginalAffineEndRingEquiv
import D5ActualSectionsEndFaceComposition

/-! The fixed-source End comparison is linear over any single genuine
top scalar on the destination, and can be read on the same inverse open
with its existing atlas name. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {V₁ V₂ : Y.Modules}
variable {B : Type u} [CommRing B]
variable (a : B →+* chartRing (⊤ : Y.Opens)) (W : X.Opens)
variable (η₁ : NativeActualRelativeSectionUnit g U V₁) (η₂ : NativeActualRelativeSectionUnit g U V₂)
variable (h₁ : η₁.IsActualAffineBaseChange W) (h₂ : η₂.IsActualAffineBaseChange W)

def actualSameOriginalAffineEndBaseLinear :
    letI : Module B (NativeActualEndOnOpen V₁ (g ⁻¹ᵁ W)) :=
      nativeActualEndOnOpenBaseModule a (g ⁻¹ᵁ W) V₁
    letI : Module B (NativeActualEndOnOpen V₂ (g ⁻¹ᵁ W)) :=
      nativeActualEndOnOpenBaseModule a (g ⁻¹ᵁ W) V₂
    NativeActualEndOnOpen V₁ (g ⁻¹ᵁ W) ≃ₗ[B] NativeActualEndOnOpen V₂ (g ⁻¹ᵁ W) := by
  letI : Module B (NativeActualEndOnOpen V₁ (g ⁻¹ᵁ W)) :=
    nativeActualEndOnOpenBaseModule a (g ⁻¹ᵁ W) V₁
  letI : Module B (NativeActualEndOnOpen V₂ (g ⁻¹ᵁ W)) :=
    nativeActualEndOnOpenBaseModule a (g ⁻¹ᵁ W) V₂
  let E := actualSameOriginalAffineEndRingEquiv W η₁ η₂ h₁ h₂
  refine
    { toFun := E
      invFun := E.symm
      left_inv := E.symm_apply_apply
      right_inv := E.apply_symm_apply
      map_add' := E.map_add
      map_smul' := ?_ }
  intro b f
  apply LinearMap.ext
  intro x
  let e := actualSameOriginalAffinePullbackIso W η₁ η₂ h₁ h₂
  let q := nativeActualOpenBaseScalar a (g ⁻¹ᵁ W)
  change e (q b • f (e.symm x)) = q b • e (f (e.symm x))
  exact e.map_smul (q b) _

theorem actualSameOriginalAffineEndBaseLinear_apply (f : NativeActualEndOnOpen V₁ (g ⁻¹ᵁ W)) :
    actualSameOriginalAffineEndBaseLinear a W η₁ η₂ h₁ h₂ f =
      actualSameOriginalAffineEndRingEquiv W η₁ η₂ h₁ h₂ f := rfl

def actualSameOriginalAffineEndBaseLinearOnOpen {L : Y.Opens} (same : g ⁻¹ᵁ W = L) :
    letI : Module B (NativeActualEndOnOpen V₁ L) := nativeActualEndOnOpenBaseModule a L V₁
    letI : Module B (NativeActualEndOnOpen V₂ L) := nativeActualEndOnOpenBaseModule a L V₂
    NativeActualEndOnOpen V₁ L ≃ₗ[B] NativeActualEndOnOpen V₂ L := by
  subst L
  exact actualSameOriginalAffineEndBaseLinear a W η₁ η₂ h₁ h₂

theorem actualSameOriginalAffineEndBaseLinearOnOpen_rfl
    (f : NativeActualEndOnOpen V₁ (g ⁻¹ᵁ W)) :
    actualSameOriginalAffineEndBaseLinearOnOpen a W η₁ η₂ h₁ h₂ rfl f =
      actualSameOriginalAffineEndRingEquiv W η₁ η₂ h₁ h₂ f := rfl

#print axioms actualSameOriginalAffineEndBaseLinear
#print axioms actualSameOriginalAffineEndBaseLinear_apply
#print axioms actualSameOriginalAffineEndBaseLinearOnOpen_rfl
end HigherReconstruction.D5ActualAffine
end
