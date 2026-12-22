import D5ActualSameOriginalAffineEndRingEquiv
import D5ActualSameOriginalAffinePullbackNatural
import D5ActualLocalizedScalarMap

/-! The fixed-source End comparison is natural on genuine
principal localizations of the actual target inverse opens.
It uses the *same* module restriction as the signed Čech rows. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {V₁ V₂ : Y.Modules}

theorem actualSameOriginalAffineEndRingEquiv_natural_of_two_denominators
    (η₁ : NativeActualRelativeSectionUnit g U V₁) (η₂ : NativeActualRelativeSectionUnit g U V₂)
    {W V : X.Opens} (h : V ≤ W) (h' : g ⁻¹ᵁ V ≤ g ⁻¹ᵁ W)
    (hW₁ : η₁.IsActualAffineBaseChange W) (hW₂ : η₂.IsActualAffineBaseChange W)
    (hV₁ : η₁.IsActualAffineBaseChange V) (hV₂ : η₂.IsActualAffineBaseChange V)
    (S₁ S₂ : Submonoid (Y.presheaf.obj (op (g ⁻¹ᵁ W))))
    (rLoc : NativeActualRingLocalizes (g ⁻¹ᵁ W) (g ⁻¹ᵁ V) h' S₂)
    (mLoc : NativeActualModuleLocalizes (g ⁻¹ᵁ W) (g ⁻¹ᵁ V) h' V₂ S₂)
    (a₁ : NativeActualEndLocalization (g ⁻¹ᵁ W) (g ⁻¹ᵁ V) h' V₁ S₁)
    (a₂ : NativeActualEndLocalization (g ⁻¹ᵁ W) (g ⁻¹ᵁ V) h' V₂ S₂)
    (f : Module.End (nativeActualPullbackRing g W) (chartSections (g ⁻¹ᵁ W) V₁)) :
    actualSameOriginalAffineEndRingEquiv V η₁ η₂ hV₁ hV₂ (a₁.map f) =
      a₂.map (actualSameOriginalAffineEndRingEquiv W η₁ η₂ hW₁ hW₂ f) := by
  let D : CommRingCat.{u} := Y.presheaf.obj (op (g ⁻¹ᵁ W))
  let E : CommRingCat.{u} := Y.presheaf.obj (op (g ⁻¹ᵁ V))
  letI : Algebra D E := (Y.presheaf.map (homOfLE h').op).hom.toAlgebra
  letI : Module D (chartSections (g ⁻¹ᵁ V) V₂) := nativeActualSectionModule _ _ h' V₂
  letI : IsScalarTower D E (chartSections (g ⁻¹ᵁ V) V₂) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let l₁ := nativeActualSectionsRestriction (g ⁻¹ᵁ W) (g ⁻¹ᵁ V) h' V₁
  let l₂ : chartSections (g ⁻¹ᵁ W) V₂ →ₗ[D] chartSections (g ⁻¹ᵁ V) V₂ :=
    nativeActualSectionsRestriction (g ⁻¹ᵁ W) (g ⁻¹ᵁ V) h' V₂
  let eW := actualSameOriginalAffinePullbackIso W η₁ η₂ hW₁ hW₂
  let eV := actualSameOriginalAffinePullbackIso V η₁ η₂ hV₁ hV₂
  have base : IsBaseChange E l₂ :=
    nativeActualSections_baseChange_ofLocalization V₂ (g ⁻¹ᵁ W) (g ⁻¹ᵁ V) h' S₂ rLoc mLoc
  refine base.algHom_ext _ _ (fun x => ?_)
  let z := eW.symm x
  have he : eV (l₁ z) = l₂ x :=
    (actualSameOriginalAffinePullbackIso_natural η₁ η₂ h h' hW₁ hW₂ hV₁ hV₂ z).trans
      (congrArg l₂ (eW.apply_symm_apply x))
  have hf : eV (l₁ (f z)) = l₂ (eW (f z)) :=
    actualSameOriginalAffinePullbackIso_natural η₁ η₂ h h' hW₁ hW₂ hV₁ hV₂ (f z)
  change eV ((a₁.map f) (eV.symm (l₂ x))) =
    (a₂.map (actualSameOriginalAffineEndRingEquiv W η₁ η₂ hW₁ hW₂ f)) (l₂ x)
  calc
    _ = eV ((a₁.map f) (l₁ z)) := by rw [← he, eV.symm_apply_apply]
    _ = eV (l₁ (f z)) := congrArg eV (a₁.reads f z)
    _ = l₂ (eW (f z)) := hf
    _ = _ := (a₂.reads (actualSameOriginalAffineEndRingEquiv W η₁ η₂ hW₁ hW₂ f) x).symm

#print axioms actualSameOriginalAffineEndRingEquiv_natural_of_two_denominators
end HigherReconstruction.D5ActualAffine
end
