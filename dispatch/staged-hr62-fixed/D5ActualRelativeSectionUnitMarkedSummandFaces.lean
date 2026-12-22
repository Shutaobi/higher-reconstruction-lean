import D5ActualRelativeSectionUnitMarkedSummand

/-! Local equations for the induced unit of the very same idempotent
summand. Only the exact intertwining of its two marked projections on
this original chart is needed; no formal flatness of the time cut. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

def actualMarkedSectionsAt (W : X.Opens) {U V : X.Modules} (f : U ⟶ V) :
    chartSections W U →ₗ[X.presheaf.obj (op W)] chartSections W V :=
  (f.val.app (op W)).hom

theorem actualMarkedSectionsAt_comp_apply (W : X.Opens) {U V Z : X.Modules} (f : U ⟶ V) (h : V ⟶ Z)
    (x : chartSections W U) :
    actualMarkedSectionsAt W (f ≫ h) x = actualMarkedSectionsAt W h (actualMarkedSectionsAt W f x) := rfl

namespace NativeActualRelativeSectionUnit
variable {g : Y ⟶ X} {U : X.Modules} {V : Y.Modules} {e : End U} {e' : End V}
variable (η : NativeActualRelativeSectionUnit g U V) (W : X.Opens)

def IntertwinesOriginalMarkAt : Prop :=
  ∀ x : chartSections W U,
    actualMarkedSectionsAt (g ⁻¹ᵁ W) e' (η.nat.app (op W) x) =
      η.nat.app (op W) (actualMarkedSectionsAt W e x)

theorem onOriginalMarkedSummand_inclusion_at
    (P : NativeActualMarkedModuleSummand U e) (Q : NativeActualMarkedModuleSummand V e')
    (h : η.IntertwinesOriginalMarkAt (e := e) (e' := e') W) (x : chartSections W P.summand) :
    actualMarkedSectionsAt (g ⁻¹ᵁ W) Q.incl ((η.onOriginalMarkedSummand P Q).nat.app (op W) x) =
      η.nat.app (op W) (actualMarkedSectionsAt W P.incl x) := by
  rw [onOriginalMarkedSummand_apply]
  let W' := g ⁻¹ᵁ W
  change actualMarkedSectionsAt W' Q.incl (actualMarkedSectionsAt W' Q.proj
    (η.nat.app (op W) (actualMarkedSectionsAt W P.incl x))) = _
  rw [← actualMarkedSectionsAt_comp_apply W' Q.proj Q.incl, Q.mark, h,
    ← actualMarkedSectionsAt_comp_apply W P.incl e, P.incl_mark]

theorem onOriginalMarkedSummand_projection_at
    (P : NativeActualMarkedModuleSummand U e) (Q : NativeActualMarkedModuleSummand V e')
    (h : η.IntertwinesOriginalMarkAt (e := e) (e' := e') W) (x : chartSections W U) :
    (η.onOriginalMarkedSummand P Q).nat.app (op W) (actualMarkedSectionsAt W P.proj x) =
      actualMarkedSectionsAt (g ⁻¹ᵁ W) Q.proj (η.nat.app (op W) x) := by
  rw [onOriginalMarkedSummand_apply]
  let W' := g ⁻¹ᵁ W
  change actualMarkedSectionsAt W' Q.proj (η.nat.app (op W)
    (actualMarkedSectionsAt W P.incl (actualMarkedSectionsAt W P.proj x))) = _
  rw [← actualMarkedSectionsAt_comp_apply W P.proj P.incl, P.mark, ← h,
    ← actualMarkedSectionsAt_comp_apply W' e' Q.proj, Q.mark_proj]

#print axioms actualMarkedSectionsAt_comp_apply
#print axioms onOriginalMarkedSummand_inclusion_at
#print axioms onOriginalMarkedSummand_projection_at
end NativeActualRelativeSectionUnit
end HigherReconstruction.D5ActualAffine
end
