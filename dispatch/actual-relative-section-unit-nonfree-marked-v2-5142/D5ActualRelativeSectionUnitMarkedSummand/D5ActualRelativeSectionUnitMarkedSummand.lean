import D5ActualRelativeSectionUnitPostcompose

/-! Transport the literal section unit of one chosen bundle to a
specified summand selected by a marked idempotent. Both maps are
actual sheaf module morphisms, not an unlabelled equivalence of End. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

/-- A chosen splitting of the indicated endomorphism of a literal bundle. -/
structure NativeActualMarkedModuleSummand (T : X.Modules) (e : End T) where
  summand : X.Modules
  incl : summand ⟶ T
  proj : T ⟶ summand
  split : incl ≫ proj = 𝟙 summand
  mark : proj ≫ incl = e

namespace NativeActualMarkedModuleSummand
variable {T : X.Modules} {e : End T} (P : NativeActualMarkedModuleSummand T e)

theorem incl_mark : P.incl ≫ e = P.incl := by
  calc
    _ = P.incl ≫ (P.proj ≫ P.incl) := congrArg (P.incl ≫ ·) P.mark.symm
    _ = _ := by rw [← Category.assoc, P.split, Category.id_comp]

theorem mark_proj : e ≫ P.proj = P.proj := by
  calc
    _ = (P.proj ≫ P.incl) ≫ P.proj := congrArg (· ≫ P.proj) P.mark.symm
    _ = _ := by rw [Category.assoc, P.split, Category.comp_id]
end NativeActualMarkedModuleSummand

namespace NativeActualRelativeSectionUnit
variable {g : Y ⟶ X} {M U : X.Modules} {V : Y.Modules}

def precomposeOriginalModule (η : NativeActualRelativeSectionUnit g U V) (i : M ⟶ U) :
    NativeActualRelativeSectionUnit g M V where
  nat := (PresheafOfModules.toPresheaf _).map i.val ≫ η.nat
  smul_app W r x := by
    let F : chartSections W M →ₗ[X.presheaf.obj (op W)] chartSections W U := (i.val.app (op W)).hom
    let a : Y.presheaf.obj (op (g ⁻¹ᵁ W)) := (g.app W).hom r
    let z : chartSections (g ⁻¹ᵁ W) V := η.nat.app (op W) (F x)
    change η.nat.app (op W) (F (r • x)) = a • z
    rw [F.map_smul]
    exact η.smul_app W r (F x)

theorem precomposeOriginalModule_apply (η : NativeActualRelativeSectionUnit g U V) (i : M ⟶ U)
    (W : X.Opens) (x : chartSections W M) :
    (η.precomposeOriginalModule i).nat.app (op W) x = η.nat.app (op W) (i.val.app (op W) x) := rfl

variable {e : End U} {e' : End V}

def onOriginalMarkedSummand (η : NativeActualRelativeSectionUnit g U V)
    (P : NativeActualMarkedModuleSummand U e) (Q : NativeActualMarkedModuleSummand V e') :
    NativeActualRelativeSectionUnit g P.summand Q.summand :=
  (η.precomposeOriginalModule P.incl).postcompose Q.proj

theorem onOriginalMarkedSummand_apply (η : NativeActualRelativeSectionUnit g U V)
    (P : NativeActualMarkedModuleSummand U e) (Q : NativeActualMarkedModuleSummand V e')
    (W : X.Opens) (x : chartSections W P.summand) :
    (η.onOriginalMarkedSummand P Q).nat.app (op W) x =
      Q.proj.val.app (op (g ⁻¹ᵁ W)) (η.nat.app (op W) (P.incl.val.app (op W) x)) := rfl

#print axioms NativeActualMarkedModuleSummand.incl_mark
#print axioms NativeActualMarkedModuleSummand.mark_proj
#print axioms precomposeOriginalModule_apply
#print axioms onOriginalMarkedSummand_apply
end NativeActualRelativeSectionUnit
end HigherReconstruction.D5ActualAffine
end
