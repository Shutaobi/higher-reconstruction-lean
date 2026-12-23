import HigherReconstruction.PaperJoins.Sec081D5OriginalStructuralSheafSelectedRead
import HigherReconstruction.GLTriple
import HigherReconstruction.HAMod

/-! The time cut of the actual End(U)-action on a section of U.
For a nonempty affine of the physical cover, this is the pointwise equality
used by beta_End and beta_U. No End-of-global-sections isomorphism occurs. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open AlgebraicGeometry CategoryTheory Opposite
universe u
set_option autoImplicit false

variable {K : Type u} [Field K] {c : K} {X : Scheme.{u}}

/-- The actual time parameter, restricted by the given structure morphism to W. -/
def originalSectionChartTime22
    (f : X ⟶ Spec (CommRingCat.of (Local.BaseRing c))) (W : X.Opensᵒᵖ) :
    X.presheaf.obj W :=
  let r : op (⊤ : X.Opens) ⟶ W :=
    (homOfLE (show W.unop ≤ ⊤ from le_top)).op
  (X.presheaf.map r).hom
    (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (Local.BaseRing c))).inv.hom (Local.time c)))

/-- In the singleton slots of originalPhysicalSurfaceAugment22, a_W is the
actual component of the sheaf morphism. The RHS uses the canonical global
section action. Restriction of ax and application of the reduced a to x
agree before any identification of the reduced End with the whole End. -/
theorem originalCutActualSheafActionOnSection22
    (f : X ⟶ Spec (CommRingCat.of (Local.BaseRing c))) (U : X.Modules)
    (W : X.Opensᵒᵖ) (a : CategoryTheory.End U) (x : U.sections) :
    let P : ModuleCat (X.presheaf.obj W) := U.val.obj W
    let τ : X.presheaf.obj W := originalSectionChartTime22 f W
    let aW : Module.End (X.presheaf.obj W) P := (a.asHom.val.app W).hom
    let xW : P := x.val W
    let axW : P := (SheafOfModules.sectionsMap a.asHom x).val W
    Cech.Time.cut τ aW (Cech.Time.reduce τ P xW) = Cech.Time.reduce τ P axW := rfl

#print axioms originalCutActualSheafActionOnSection22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
