import D5ActualSectionsEndQCLocalization
import D5ActualSectionsRestrictionOver

/-! A scalar-valued map on the same actual module extends uniquely to a
specified principal localization of the same open. This is the Hom(T,O)
local extension needed for the marked projection on smaller principal
opens, not a separate choice of a local trivialization. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
universe u
variable {X : Scheme.{u}}

theorem nativeActualSections_baseChange_ofLocalization
    (T : X.Modules) (U W : X.Opens) (h : W ≤ U)
    (S : Submonoid (X.presheaf.obj (op U)))
    (rLoc : NativeActualRingLocalizes U W h S) (mLoc : NativeActualModuleLocalizes U W h T S) :
    let R : CommRingCat.{u} := X.presheaf.obj (op U)
    let D : CommRingCat.{u} := X.presheaf.obj (op W)
    letI : Algebra R D := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    letI : Module R (chartSections W T) := nativeActualSectionModule U W h T
    letI : IsScalarTower R D (chartSections W T) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    let r : chartSections U T →ₗ[R] chartSections W T := nativeActualSectionsRestriction U W h T
    IsBaseChange (R := R) (M := chartSections U T) (N := chartSections W T) D r := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Algebra R D := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : Module R (chartSections W T) := nativeActualSectionModule U W h T
  letI : IsScalarTower R D (chartSections W T) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let r : chartSections U T →ₗ[R] chartSections W T := nativeActualSectionsRestriction U W h T
  letI : IsLocalization S D := rLoc
  letI : IsLocalizedModule S r := mLoc
  exact IsBaseChange.of_equiv (nativeSectionTensorComparison (D:=D) S r)
    (nativeSectionTensorComparison_one (D:=D) S r)

def nativeActualScalarMap_localize
    (T : X.Modules) (U W : X.Opens) (h : W ≤ U)
    (S : Submonoid (X.presheaf.obj (op U)))
    (rLoc : NativeActualRingLocalizes U W h S) (mLoc : NativeActualModuleLocalizes U W h T S)
    (p : chartSections U T →ₗ[X.presheaf.obj (op U)] X.presheaf.obj (op U)) :
    chartSections W T →ₗ[X.presheaf.obj (op W)] X.presheaf.obj (op W) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Algebra R D := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : Module R (chartSections W T) := nativeActualSectionModule U W h T
  letI : IsScalarTower R D (chartSections W T) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact (nativeActualSections_baseChange_ofLocalization T U W h S rLoc mLoc).lift
    ((Algebra.linearMap R D).comp p)

theorem nativeActualScalarMap_localize_reads
    (T : X.Modules) (U W : X.Opens) (h : W ≤ U)
    (S : Submonoid (X.presheaf.obj (op U)))
    (rLoc : NativeActualRingLocalizes U W h S) (mLoc : NativeActualModuleLocalizes U W h T S)
    (p : chartSections U T →ₗ[X.presheaf.obj (op U)] X.presheaf.obj (op U)) (x : chartSections U T) :
    nativeActualScalarMap_localize T U W h S rLoc mLoc p (nativeActualSectionsRestriction U W h T x) =
      nativeActualOpenRingRestriction U W h (p x) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Algebra R D := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : Module R (chartSections W T) := nativeActualSectionModule U W h T
  letI : IsScalarTower R D (chartSections W T) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact (nativeActualSections_baseChange_ofLocalization T U W h S rLoc mLoc).lift_eq
    ((Algebra.linearMap R D).comp p) x

#print axioms nativeActualSections_baseChange_ofLocalization
#print axioms nativeActualScalarMap_localize
#print axioms nativeActualScalarMap_localize_reads
end HigherReconstruction.D5ActualAffine
end
