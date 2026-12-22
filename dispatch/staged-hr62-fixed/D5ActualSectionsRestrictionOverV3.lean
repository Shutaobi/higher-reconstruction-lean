import D5ActualAtlasSectionsRestriction

/-! Scalar towers over the original source open for literal section
restrictions on its subopens. The tower is the original structure
presheaf composition, not a chosen map of abstract coordinate rings. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

def nativeActualOpenRingRestriction (U V : X.Opens) (h : V ≤ U) :
    chartRing U →+* chartRing V :=
  (X.presheaf.map (homOfLE h).op).hom

theorem nativeActualOpenRingRestriction_comp_apply
    (U V W : X.Opens) (hVU : V ≤ U) (hWV : W ≤ V) (a : chartRing U) :
    nativeActualOpenRingRestriction U W (hWV.trans hVU) a =
      nativeActualOpenRingRestriction V W hWV (nativeActualOpenRingRestriction U V hVU a) := by
  let i : op U ⟶ op V := (homOfLE hVU).op
  let j : op V ⟶ op W := (homOfLE hWV).op
  have hcomp : i ≫ j = (homOfLE (hWV.trans hVU)).op := Subsingleton.elim _ _
  have hc := congrArg (fun k : X.presheaf.obj (op U) ⟶ X.presheaf.obj (op W) => k a)
    (X.presheaf.map_comp i j)
  rw [hcomp] at hc
  exact hc

theorem nativeActualSectionModule_over_tower
    (U V W : X.Opens) (hVU : V ≤ U) (hWV : W ≤ V) (T : X.Modules) :
    letI : Algebra (X.presheaf.obj (op U)) (X.presheaf.obj (op V)) := (nativeActualOpenRingRestriction U V hVU).toAlgebra
    letI : Module (X.presheaf.obj (op V)) (chartSections W T) := nativeActualSectionModule V W hWV T
    letI : Module (X.presheaf.obj (op U)) (chartSections W T) := nativeActualSectionModule U W (hWV.trans hVU) T
    IsScalarTower (X.presheaf.obj (op U)) (X.presheaf.obj (op V)) (chartSections W T) := by
  letI : Algebra (X.presheaf.obj (op U)) (X.presheaf.obj (op V)) := (nativeActualOpenRingRestriction U V hVU).toAlgebra
  letI : Module (X.presheaf.obj (op V)) (chartSections W T) := nativeActualSectionModule V W hWV T
  letI : Module (X.presheaf.obj (op U)) (chartSections W T) := nativeActualSectionModule U W (hWV.trans hVU) T
  apply IsScalarTower.of_algebraMap_smul
  intro a x
  change nativeActualOpenRingRestriction V W hWV (nativeActualOpenRingRestriction U V hVU a) • x =
    nativeActualOpenRingRestriction U W (hWV.trans hVU) a • x
  exact congrArg (fun b : chartRing W => b • x)
    (nativeActualOpenRingRestriction_comp_apply U V W hVU hWV a).symm

def nativeActualSectionsRestrictionOver
    (U V W : X.Opens) (hVU : V ≤ U) (hWV : W ≤ V) (T : X.Modules) :
    letI : Module (X.presheaf.obj (op U)) (chartSections V T) := nativeActualSectionModule U V hVU T
    letI : Module (X.presheaf.obj (op U)) (chartSections W T) := nativeActualSectionModule U W (hWV.trans hVU) T
    chartSections V T →ₗ[X.presheaf.obj (op U)] chartSections W T := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := X.presheaf.obj (op V)
  letI : Algebra R D := (nativeActualOpenRingRestriction U V hVU).toAlgebra
  letI : Module D (chartSections W T) := nativeActualSectionModule V W hWV T
  letI : Module R (chartSections V T) := nativeActualSectionModule U V hVU T
  letI : Module R (chartSections W T) := nativeActualSectionModule U W (hWV.trans hVU) T
  letI : IsScalarTower R D (chartSections V T) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower R D (chartSections W T) := nativeActualSectionModule_over_tower U V W hVU hWV T
  let res : chartSections V T →ₗ[D] chartSections W T :=
    nativeActualSectionsRestriction V W hWV T
  exact res.restrictScalars R

theorem nativeActualSectionsRestrictionOver_apply
    (U V W : X.Opens) (hVU : V ≤ U) (hWV : W ≤ V) (T : X.Modules) (x : chartSections V T) :
    nativeActualSectionsRestrictionOver U V W hVU hWV T x =
      nativeActualSectionsRestriction V W hWV T x := rfl

#print axioms nativeActualOpenRingRestriction_comp_apply
#print axioms nativeActualSectionModule_over_tower
#print axioms nativeActualSectionsRestrictionOver_apply
end HigherReconstruction.D5ActualAffine
end
