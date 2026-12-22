import D5ActualMeetCoefficientModuleMapAdditiveLaws
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits

/-! The actual local functional of T is the specified off-diagonal
block of End(O × T), with the canonical original structure factor.
This is a bijection of the literal meet Hom and fixed block; it does
not yet construct a new module sheaf or select a Pvb. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
variable {X : Scheme.{u}} (T : X.Modules)

abbrev nativeActualFunctionalBlockAmbient := nativeStructureModule X ⨯ T

def nativeActualFunctionalBlockUnitInclusion : nativeStructureModule X ⟶ nativeActualFunctionalBlockAmbient T :=
  Limits.prod.lift (𝟙 _) (0 : nativeStructureModule X ⟶ T)

def nativeActualFunctionalBlockBundleInclusion : T ⟶ nativeActualFunctionalBlockAmbient T :=
  Limits.prod.lift (0 : T ⟶ nativeStructureModule X) (𝟙 T)

variable (W : X.Opens)

abbrev NativeActualMeetFunctionalHom :=
  nativeActualMeetCoefficientSheaf W T ⟶ nativeActualMeetCoefficientSheaf W (nativeStructureModule X)

def nativeActualMeetFunctionalIntoBlock (f : NativeActualMeetFunctionalHom T W) :
    End (nativeActualMeetCoefficientSheaf W (nativeActualFunctionalBlockAmbient T)) :=
  nativeActualMeetCoefficientModuleMap W (Limits.prod.snd : nativeActualFunctionalBlockAmbient T ⟶ T) ≫
    f ≫ nativeActualMeetCoefficientModuleMap W (nativeActualFunctionalBlockUnitInclusion T)

def nativeActualMeetFunctionalOutOfBlock
    (g : End (nativeActualMeetCoefficientSheaf W (nativeActualFunctionalBlockAmbient T))) :
    NativeActualMeetFunctionalHom T W :=
  nativeActualMeetCoefficientModuleMap W (nativeActualFunctionalBlockBundleInclusion T) ≫
    g ≫ nativeActualMeetCoefficientModuleMap W
      (Limits.prod.fst : nativeActualFunctionalBlockAmbient T ⟶ nativeStructureModule X)

theorem nativeActualMeetFunctionalOutOfBlock_into (f : NativeActualMeetFunctionalHom T W) :
    nativeActualMeetFunctionalOutOfBlock T W (nativeActualMeetFunctionalIntoBlock T W f) = f := by
  let B := nativeActualFunctionalBlockAmbient T
  let jt := nativeActualMeetCoefficientModuleMap W (nativeActualFunctionalBlockBundleInclusion T)
  let pt := nativeActualMeetCoefficientModuleMap W (Limits.prod.snd : B ⟶ T)
  let jo := nativeActualMeetCoefficientModuleMap W (nativeActualFunctionalBlockUnitInclusion T)
  let po := nativeActualMeetCoefficientModuleMap W (Limits.prod.fst : B ⟶ nativeStructureModule X)
  have ht : jt ≫ pt = 𝟙 _ := by
    rw [← nativeActualMeetCoefficientModuleMap_comp W]
    simp only [nativeActualFunctionalBlockBundleInclusion, Limits.prod.lift_snd,
      nativeActualMeetCoefficientModuleMap_id]
  have ho : jo ≫ po = 𝟙 _ := by
    rw [← nativeActualMeetCoefficientModuleMap_comp W]
    simp only [nativeActualFunctionalBlockUnitInclusion, Limits.prod.lift_fst,
      nativeActualMeetCoefficientModuleMap_id]
  calc
    _ = (jt ≫ pt) ≫ f ≫ (jo ≫ po) := by
      change jt ≫ (pt ≫ f ≫ jo) ≫ po = _
      simp only [Category.assoc]
    _ = f := by rw [ht, ho, Category.id_comp, Category.comp_id]

def nativeActualMeetFunctionalBlockProject
    (g : End (nativeActualMeetCoefficientSheaf W (nativeActualFunctionalBlockAmbient T))) :
    End (nativeActualMeetCoefficientSheaf W (nativeActualFunctionalBlockAmbient T)) :=
  nativeActualMeetFunctionalIntoBlock T W (nativeActualMeetFunctionalOutOfBlock T W g)

def nativeActualMeetFunctionalFixedBlock :
    {g : End (nativeActualMeetCoefficientSheaf W (nativeActualFunctionalBlockAmbient T)) //
      nativeActualMeetFunctionalBlockProject T W g = g} ≃ NativeActualMeetFunctionalHom T W where
  toFun g := nativeActualMeetFunctionalOutOfBlock T W g.val
  invFun f := ⟨nativeActualMeetFunctionalIntoBlock T W f,
    congrArg (nativeActualMeetFunctionalIntoBlock T W) (nativeActualMeetFunctionalOutOfBlock_into T W f)⟩
  left_inv g := Subtype.ext g.property
  right_inv := nativeActualMeetFunctionalOutOfBlock_into T W

#print axioms nativeActualMeetFunctionalOutOfBlock_into
#print axioms nativeActualMeetFunctionalFixedBlock
end HigherReconstruction.D5ActualAffine
end
