import HigherReconstruction.HR67NativeMarkedP1OOneOverlapModuleIso
import HigherReconstruction.HR67SameFActualModuleDirectImagePostcompose
import HigherReconstruction.HR67SameFActualModuleDirectImageCompositeIso
import D5ActualRelativeStructureUnitCanonical
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-! The global native sheaf from the positive marked overlap. It is
a pullback in the actual module sheaf category of the same P¹, not
a model of global sections. On the right we restrict through the
original reciprocal comparison, then transport from its frame to
the left frame by t. The local-frame verification is separate. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open NativeActualRelativeSectionUnit
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (R : Type u) [CommRing R]

def nativeSameFMarkedP1OOneCommonIncl : lineCommon R ⟶ markedP1 R :=
  lineLeft R ≫ lineInclude R false

abbrev nativeSameFMarkedP1OOneChartPush (b : Bool) : (markedP1 R).Modules :=
  nativeActualModuleDirectImage (lineInclude R b) (nativeStructureModule (lineAffine R))

abbrev nativeSameFMarkedP1OOneCommonPush : (markedP1 R).Modules :=
  nativeActualModuleDirectImage (nativeSameFMarkedP1OOneCommonIncl R) (nativeStructureModule (lineCommon R))

def nativeSameFMarkedP1OOneLeftOverlap :
    nativeSameFMarkedP1OOneChartPush R false ⟶ nativeSameFMarkedP1OOneCommonPush R :=
  nativeSameFActualModuleDirectImageMap (lineInclude R false)
      (nativeActualRelativeStructureUnit (lineLeft R)).toDirectImageHom ≫
    (nativeSameFActualModuleDirectImageCompositeIso
      (lineInclude R false) (lineLeft R) (nativeStructureModule (lineCommon R))).inv

def nativeSameFMarkedP1OOneRightOverlapUntwisted :
    nativeSameFMarkedP1OOneChartPush R true ⟶ nativeSameFMarkedP1OOneCommonPush R := by
  let O := nativeStructureModule (lineCommon R)
  let h : lineRight R ≫ lineInclude R true = nativeSameFMarkedP1OOneCommonIncl R :=
    (lineOverlap_agrees R).symm
  exact (nativeSameFActualModuleDirectImageMap (lineInclude R true)
      (nativeActualRelativeStructureUnit (lineRight R)).toDirectImageHom ≫
    (nativeSameFActualModuleDirectImageCompositeIso (lineInclude R true) (lineRight R) O).inv) ≫
      (eqToIso (congrArg (fun k : lineCommon R ⟶ markedP1 R => nativeActualModuleDirectImage k O) h)).hom

def nativeSameFMarkedP1OOneRightOverlap :
    nativeSameFMarkedP1OOneChartPush R true ⟶ nativeSameFMarkedP1OOneCommonPush R :=
  nativeSameFMarkedP1OOneRightOverlapUntwisted R ≫
    nativeSameFActualModuleDirectImageMap (nativeSameFMarkedP1OOneCommonIncl R)
      (nativeSameFMarkedP1OOneOverlapModuleIso R).hom

def nativeSameFMarkedP1OOneGlued : (markedP1 R).Modules :=
  pullback (nativeSameFMarkedP1OOneLeftOverlap R) (nativeSameFMarkedP1OOneRightOverlap R)

def nativeSameFMarkedP1OOneLeftFrame :
    nativeSameFMarkedP1OOneGlued R ⟶ nativeSameFMarkedP1OOneChartPush R false :=
  pullback.fst _ _

def nativeSameFMarkedP1OOneRightFrame :
    nativeSameFMarkedP1OOneGlued R ⟶ nativeSameFMarkedP1OOneChartPush R true :=
  pullback.snd _ _

theorem nativeSameFMarkedP1OOneGlued_condition :
    nativeSameFMarkedP1OOneLeftFrame R ≫ nativeSameFMarkedP1OOneLeftOverlap R =
      nativeSameFMarkedP1OOneRightFrame R ≫ nativeSameFMarkedP1OOneRightOverlap R :=
  pullback.condition

theorem nativeSameFMarkedP1OOneGlued_sections_condition (W : (markedP1 R).Opens)
    (z : chartSections W (nativeSameFMarkedP1OOneGlued R)) :
    (nativeSameFMarkedP1OOneLeftOverlap R).val.app (op W)
        ((nativeSameFMarkedP1OOneLeftFrame R).val.app (op W) z) =
      (nativeSameFMarkedP1OOneRightOverlap R).val.app (op W)
        ((nativeSameFMarkedP1OOneRightFrame R).val.app (op W) z) :=
  congrArg (fun k : nativeSameFMarkedP1OOneGlued R ⟶ nativeSameFMarkedP1OOneCommonPush R =>
    k.val.app (op W) z) (nativeSameFMarkedP1OOneGlued_condition R)

#print axioms nativeSameFMarkedP1OOneGlued
#print axioms nativeSameFMarkedP1OOneGlued_condition
#print axioms nativeSameFMarkedP1OOneGlued_sections_condition
end HigherReconstruction.D5ActualAffine
end
