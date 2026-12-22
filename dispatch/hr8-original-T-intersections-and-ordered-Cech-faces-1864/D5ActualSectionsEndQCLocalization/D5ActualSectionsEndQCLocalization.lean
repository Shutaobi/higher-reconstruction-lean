import D5ActualSectionEndExistsLocalizedOpen

/-! The End-module localization on a genuine pair of opens, computed from
the actual restriction of the same finite-projective section module.
This is the principal-locality criterion needed for End(T), without
asserting that the original geometric T or its locality has been found. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
universe u
variable {X : Scheme.{u}}

abbrev NativeActualEndOnOpen (T : X.Modules) (U : X.Opens) :=
  Module.End (X.presheaf.obj (op U)) (chartSections U T)

def nativeActualEndOnOpenModule (U W : X.Opens) (h : W ≤ U) (T : X.Modules) :
    Module (X.presheaf.obj (op U)) (NativeActualEndOnOpen T W) :=
  Module.compHom (NativeActualEndOnOpen T W) (X.presheaf.map (homOfLE h).op).hom

abbrev NativeActualEndFaceMap (U W : X.Opens) (h : W ≤ U) (T : X.Modules) :=
  letI : Module (X.presheaf.obj (op U)) (NativeActualEndOnOpen T W) := nativeActualEndOnOpenModule U W h T
  NativeActualEndOnOpen T U →ₗ[X.presheaf.obj (op U)] NativeActualEndOnOpen T W

abbrev NativeActualRingLocalizes (U W : X.Opens) (h : W ≤ U) (S : Submonoid (X.presheaf.obj (op U))) :=
  letI : Algebra (X.presheaf.obj (op U)) (X.presheaf.obj (op W)) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  IsLocalization S (X.presheaf.obj (op W))

abbrev NativeActualModuleLocalizes (U W : X.Opens) (h : W ≤ U)
    (T : X.Modules) (S : Submonoid (X.presheaf.obj (op U))) :=
  letI : Module (X.presheaf.obj (op U)) (chartSections W T) := nativeActualSectionModule U W h T
  IsLocalizedModule S
    (show chartSections U T →ₗ[X.presheaf.obj (op U)] chartSections W T from
      nativeActualSectionsRestriction U W h T)

structure NativeActualEndLocalization (U W : X.Opens) (h : W ≤ U)
    (T : X.Modules) (S : Submonoid (X.presheaf.obj (op U))) where
  map : NativeActualEndFaceMap U W h T
  reads : ∀ (f : NativeActualEndOnOpen T U) (x : chartSections U T),
    map f (nativeActualSectionsRestriction U W h T x) = nativeActualSectionsRestriction U W h T (f x)
  localizes : letI : Module (X.presheaf.obj (op U)) (NativeActualEndOnOpen T W) :=
      nativeActualEndOnOpenModule U W h T
    IsLocalizedModule S map

def nativeActualFiniteProjectiveEndLocalization
    (U W : X.Opens) (h : W ≤ U) (T : X.Modules) (S : Submonoid (X.presheaf.obj (op U)))
    (ringLoc : NativeActualRingLocalizes U W h S)
    (modLoc : NativeActualModuleLocalizes U W h T S)
    (fin : Module.Finite (X.presheaf.obj (op U)) (chartSections U T))
    (proj : Module.Projective (X.presheaf.obj (op U)) (chartSections U T)) :
    NativeActualEndLocalization U W h T S := by
  let A : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Algebra A D := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : IsLocalization S D := ringLoc
  letI : Module A (chartSections W T) := nativeActualSectionModule U W h T
  letI : IsScalarTower A D (chartSections W T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : Module A (Module.End D (chartSections W T)) := nativeActualEndOnOpenModule U W h T
  letI : IsScalarTower A D (Module.End D (chartSections W T)) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : Module.Finite A (chartSections U T) := fin
  letI : Module.Projective A (chartSections U T) := proj
  let r : chartSections U T →ₗ[A] chartSections W T := nativeActualSectionsRestriction U W h T
  letI : IsLocalizedModule S r := modLoc
  let e : D ⊗[A] chartSections U T ≃ₗ[D] chartSections W T :=
    nativeSectionTensorComparison (D:=D) S r
  refine ⟨nativeEndRestriction e, ?_, nativeEndRestriction_localized S e⟩
  intro f x
  have read (v : chartSections U T) : e ((1 : D) ⊗ₜ[A] v) = r v :=
    nativeSectionTensorComparison_one (D:=D) S r v
  have he := nativeEndRestriction_apply e f x
  rw [read x, read (f x)] at he
  exact he

theorem nativeActualEndLocalization_reads_actualSheafEnd
    (U W : X.Opens) (h : W ≤ U) (T : X.Modules) (S : Submonoid (X.presheaf.obj (op U)))
    (ringLoc : NativeActualRingLocalizes U W h S)
    (modLoc : NativeActualModuleLocalizes U W h T S)
    (f : T ⟶ T) (r : NativeActualEndLocalization U W h T S) :
    r.map (evalLinear U T f) = evalLinear W T f := by
  obtain ⟨g, _, unique⟩ := nativeActualSectionEnd_existsUnique_on_localizedOpen U W h T S
    ringLoc modLoc (evalLinear U T f)
  exact (unique _ (r.reads _)).trans
    ((unique _ (fun x => evalLinear_restrict U W h T f x)).symm)

#print axioms nativeActualFiniteProjectiveEndLocalization
#print axioms nativeActualEndLocalization_reads_actualSheafEnd
end HigherReconstruction.D5ActualAffine
end
