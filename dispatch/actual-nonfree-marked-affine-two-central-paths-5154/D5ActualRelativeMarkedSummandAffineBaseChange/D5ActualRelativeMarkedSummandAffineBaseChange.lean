import D5ActualRelativeSectionUnitMarkedSummandFaces
import D5ActualSplitSummandAffineBaseChange

/-! The original relative tensor comparison on an actual chart
restricts to the same marked nonfree summand, also when the base
change to the central fibre is not flat. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {T : Y.Modules}
variable {e : End U} {e' : End T}

theorem onOriginalMarkedSummand_isActualAffineBaseChange
    (η : NativeActualRelativeSectionUnit g U T) (W : X.Opens)
    (P : NativeActualMarkedModuleSummand U e) (Q : NativeActualMarkedModuleSummand T e')
    (base : η.IsActualAffineBaseChange W) (mark : η.IntertwinesOriginalMarkAt (e := e) (e' := e') W) :
    (η.onOriginalMarkedSummand P Q).IsActualAffineBaseChange W := by
  let W' := g ⁻¹ᵁ W
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections W' T) := Module.compHom (chartSections W' T) (g.app W).hom
  letI : Module R (chartSections W' Q.summand) :=
    Module.compHom (chartSections W' Q.summand) (g.app W).hom
  letI : IsScalarTower R D (chartSections W' T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower R D (chartSections W' Q.summand) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have hb : IsBaseChange D (η.sectionAt W) := base
  change IsBaseChange D ((η.onOriginalMarkedSummand P Q).sectionAt W)
  refine actualSplitSummand_isBaseChange (η.sectionAt W) ((η.onOriginalMarkedSummand P Q).sectionAt W) hb
    (actualMarkedSectionsAt W P.incl) (actualMarkedSectionsAt W P.proj)
    (actualMarkedSectionsAt W' Q.incl) (actualMarkedSectionsAt W' Q.proj) ?_ ?_ ?_ ?_
  · intro x
    simpa only [actualMarkedSectionsAt_comp_apply] using
      congrArg (fun f => actualMarkedSectionsAt W f x) P.split
  · intro x
    simpa only [actualMarkedSectionsAt_comp_apply] using
      congrArg (fun f => actualMarkedSectionsAt W' f x) Q.split
  · intro x
    simpa only [sectionAt_apply] using η.onOriginalMarkedSummand_inclusion_at W P Q mark x
  · intro x
    simpa only [sectionAt_apply] using η.onOriginalMarkedSummand_projection_at W P Q mark x

#print axioms onOriginalMarkedSummand_isActualAffineBaseChange
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
