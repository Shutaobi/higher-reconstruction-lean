import HigherReconstruction.HR67NativeMarkedP1OOneGlued
import D5ActualUnitInclusionFromGlobalSection

/-! Calibrate the two ordinary chart units against the same original
common-open map of the positive gluing. The unnormalized frame
coordinates on this common open satisfy exactly c_left = t c_right;
no alternate choice of chart coordinates or degree is made. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite NativeActualRelativeSectionUnit
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u

private theorem nativeSameFMarkedP1OOne_chartUnit_comp
    {X Y Z : Scheme.{u}} (g : Y ⟶ X) (h : Z ⟶ Y) :
    (nativeActualRelativeStructureUnit g).toDirectImageHom ≫
        (nativeSameFActualModuleDirectImageMap g
          (nativeActualRelativeStructureUnit h).toDirectImageHom ≫
          (nativeSameFActualModuleDirectImageCompositeIso g h (nativeStructureModule Z)).inv) =
      (nativeActualRelativeStructureUnit (h ≫ g)).toDirectImageHom := by
  apply nativeActualUnitArrow_eq_of_globalUnit
    (nativeActualModuleDirectImage (h ≫ g) (nativeStructureModule Z))
  let W : X.Opens := ⊤
  change (h.app (g ⁻¹ᵁ W)).hom ((g.app W).hom (1 : chartRing W)) =
    ((h ≫ g).app W).hom (1 : chartRing W)
  rfl

private theorem nativeSameFMarkedP1OOne_chartUnit_transport
    {X Z : Scheme.{u}} {g h : Z ⟶ X} (p : g = h) :
    (nativeActualRelativeStructureUnit g).toDirectImageHom ≫
      (eqToIso (congrArg (fun k : Z ⟶ X => nativeActualModuleDirectImage k (nativeStructureModule Z)) p)).hom =
      (nativeActualRelativeStructureUnit h).toDirectImageHom := by
  cases p
  simp

variable (R : Type u) [CommRing R]

def nativeSameFMarkedP1OOneChartUnit (b : Bool) :
    nativeStructureModule (markedP1 R) ⟶ nativeSameFMarkedP1OOneChartPush R b :=
  (nativeActualRelativeStructureUnit (lineInclude R b)).toDirectImageHom

theorem nativeSameFMarkedP1OOneLeftChartUnit_overlap :
    nativeSameFMarkedP1OOneChartUnit R false ≫ nativeSameFMarkedP1OOneLeftOverlap R =
      (nativeActualRelativeStructureUnit (nativeSameFMarkedP1OOneCommonIncl R)).toDirectImageHom :=
  nativeSameFMarkedP1OOne_chartUnit_comp (lineInclude R false) (lineLeft R)

theorem nativeSameFMarkedP1OOneRightChartUnit_overlap_untwisted :
    nativeSameFMarkedP1OOneChartUnit R true ≫ nativeSameFMarkedP1OOneRightOverlapUntwisted R =
      (nativeActualRelativeStructureUnit (nativeSameFMarkedP1OOneCommonIncl R)).toDirectImageHom := by
  let g := lineInclude R true
  let h := lineRight R
  let O := nativeStructureModule (lineCommon R)
  let k := nativeSameFMarkedP1OOneCommonIncl R
  let p : h ≫ g = k := (lineOverlap_agrees R).symm
  let s := nativeSameFActualModuleDirectImageMap g (nativeActualRelativeStructureUnit h).toDirectImageHom ≫
    (nativeSameFActualModuleDirectImageCompositeIso g h O).inv
  let t := (eqToIso (congrArg (fun w : lineCommon R ⟶ markedP1 R => nativeActualModuleDirectImage w O) p)).hom
  let u := (nativeActualRelativeStructureUnit g).toDirectImageHom
  change u ≫ (s ≫ t) = _
  calc
    _ = (u ≫ s) ≫ t := (Category.assoc u s t).symm
    _ = (nativeActualRelativeStructureUnit (h ≫ g)).toDirectImageHom ≫ t :=
      congrArg (fun w : nativeStructureModule (markedP1 R) ⟶ nativeActualModuleDirectImage (h ≫ g) O =>
        w ≫ t) (nativeSameFMarkedP1OOne_chartUnit_comp g h)
    _ = _ := nativeSameFMarkedP1OOne_chartUnit_transport p

local instance nativeSameFMarkedP1OOneTransitionCommonCommRing (V : (lineCommon R).Opens) :
    CommRing (chartRing V) :=
  inferInstanceAs (CommRing ((lineCommon R).presheaf.obj (op V)))

theorem nativeSameFMarkedP1OOneGlued_positiveTransition_reads (W : (markedP1 R).Opens)
    (z : chartSections W (nativeSameFMarkedP1OOneGlued R)) :
    let V := nativeSameFMarkedP1OOneCommonIncl R ⁻¹ᵁ W
    (show chartRing V from
      (nativeSameFMarkedP1OOneLeftOverlap R).val.app (op W)
        ((nativeSameFMarkedP1OOneLeftFrame R).val.app (op W) z)) =
      (nativeSameFMarkedP1OOneOverlapTransition R V : chartRing V) *
      (show chartRing V from
        (nativeSameFMarkedP1OOneRightOverlapUntwisted R).val.app (op W)
          ((nativeSameFMarkedP1OOneRightFrame R).val.app (op W) z)) := by
  let V := nativeSameFMarkedP1OOneCommonIncl R ⁻¹ᵁ W
  let x : chartRing V :=
    (nativeSameFMarkedP1OOneLeftOverlap R).val.app (op W)
      ((nativeSameFMarkedP1OOneLeftFrame R).val.app (op W) z)
  let y : chartRing V :=
    (nativeSameFMarkedP1OOneRightOverlapUntwisted R).val.app (op W)
      ((nativeSameFMarkedP1OOneRightFrame R).val.app (op W) z)
  change x = (nativeSameFMarkedP1OOneOverlapTransition R V : chartRing V) * y
  have e : x = (show chartRing V from (nativeSameFMarkedP1OOneOverlapModuleIso R).hom.val.app (op V) y) :=
    nativeSameFMarkedP1OOneGlued_sections_condition R W z
  exact e.trans (nativeSameFMarkedP1OOneOverlapModuleIso_hom_reads R V y)

#print axioms nativeSameFMarkedP1OOneLeftChartUnit_overlap
#print axioms nativeSameFMarkedP1OOneRightChartUnit_overlap_untwisted
#print axioms nativeSameFMarkedP1OOneGlued_positiveTransition_reads
end HigherReconstruction.D5ActualAffine
end
