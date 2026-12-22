import HigherReconstruction.HR67SameFOriginalClosedFibreAtlas
import HigherReconstruction.HR67SameFOriginalClosedFibreFaceIntoOld

/-! An affine window of the actual overlap of two members of the
same finite old atlas maps into the ordinary closed-fibre overlap
used by native gluing. Its two legs agree over both the original
scheme and the very same residue field. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R A : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (W : X.Opens)

abbrev nativeSameFOriginalClosedFibreAffineWindow : Scheme.{u} :=
  Spec (CommRingCat.of (NativeSameFClosedFibreChartRing f W))

abbrev nativeSameFOriginalClosedFibreWindow_toResidue :
    nativeSameFOriginalClosedFibreAffineWindow f W ⟶
      Spec (CommRingCat.of (NativeSameFClosedResidueRing R)) :=
  Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartResidueRead f W))

abbrev nativeSameFOriginalClosedFibreWindowLeg (a : Fin (nativeSameFFiniteAffineSize X))
    (ha : W ≤ nativeSameFFiniteAffineOpen X a) :
    nativeSameFOriginalClosedFibreAffineWindow f W ⟶ (nativeSameFOriginalClosedFibreAtlasData f).chart a :=
  Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreFaceRead f (nativeSameFFiniteAffineOpen X a) W ha))

theorem nativeSameFOriginalClosedFibreWindowLeg_toOld (a : Fin (nativeSameFFiniteAffineSize X))
    (ha : W ≤ nativeSameFFiniteAffineOpen X a) (eW : Spec A ≅ (W : Scheme)) :
    nativeSameFOriginalClosedFibreWindowLeg f W a ha ≫ chartIntoOld (nativeSameFOriginalClosedFibreAtlasData f) a =
      nativeSameFClosedFibreOpenToOld f W eW :=
  nativeSameFClosedFibreOpenToOld_face f (nativeSameFFiniteAffineOpen X a) W ha
    (nativeSameFFiniteAffineRangeIso X a) eW

theorem nativeSameFOriginalClosedFibreWindowLeg_toResidue (a : Fin (nativeSameFFiniteAffineSize X))
    (ha : W ≤ nativeSameFFiniteAffineOpen X a) :
    nativeSameFOriginalClosedFibreWindowLeg f W a ha ≫ (nativeSameFOriginalClosedFibreAtlasData f).scalar a =
      nativeSameFOriginalClosedFibreWindow_toResidue f W := by
  let U := nativeSameFFiniteAffineOpen X a
  let m := CommRingCat.ofHom (nativeSameFClosedFibreFaceRead f U W ha)
  let kU := CommRingCat.ofHom (nativeSameFClosedFibreChartResidueRead f U)
  let kW := CommRingCat.ofHom (nativeSameFClosedFibreChartResidueRead f W)
  have read : kU ≫ m = kW :=
    CommRingCat.hom_ext (nativeSameFClosedFibreFaceRead_residue f U W ha)
  change Spec.map m ≫ Spec.map kU = Spec.map kW
  rw [← Spec.map_comp, read]

variable (a b : Fin (nativeSameFFiniteAffineSize X))
  (ha : W ≤ nativeSameFFiniteAffineOpen X a) (hb : W ≤ nativeSameFFiniteAffineOpen X b)

private theorem nativeSameFOriginalClosedFibreWindowLeg_old_agrees
    (eW : Spec A ≅ (W : Scheme)) :
    nativeSameFOriginalClosedFibreWindowLeg f W a ha ≫ chartIntoOld (nativeSameFOriginalClosedFibreAtlasData f) a =
      nativeSameFOriginalClosedFibreWindowLeg f W b hb ≫ chartIntoOld (nativeSameFOriginalClosedFibreAtlasData f) b :=
  (nativeSameFOriginalClosedFibreWindowLeg_toOld f W a ha eW).trans
    (nativeSameFOriginalClosedFibreWindowLeg_toOld f W b hb eW).symm

def nativeSameFOriginalClosedFibreWindow_toPair
    (eW : Spec A ≅ (W : Scheme)) :
    nativeSameFOriginalClosedFibreAffineWindow f W ⟶ newPair (nativeSameFOriginalClosedFibreAtlasData f) a b :=
  newPairLift (nativeSameFOriginalClosedFibreAtlasData f) a b
    (nativeSameFOriginalClosedFibreWindowLeg f W a ha)
    (nativeSameFOriginalClosedFibreWindowLeg f W b hb)
    (nativeSameFOriginalClosedFibreWindowLeg_old_agrees f W a b ha hb eW)

theorem nativeSameFOriginalClosedFibreWindow_toPair_left
    (eW : Spec A ≅ (W : Scheme)) :
    nativeSameFOriginalClosedFibreWindow_toPair f W a b ha hb eW ≫
        newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a b =
      nativeSameFOriginalClosedFibreWindowLeg f W a ha :=
  newPairLift_left (nativeSameFOriginalClosedFibreAtlasData f) a b
    (nativeSameFOriginalClosedFibreWindowLeg f W a ha)
    (nativeSameFOriginalClosedFibreWindowLeg f W b hb)
    (nativeSameFOriginalClosedFibreWindowLeg_old_agrees f W a b ha hb eW)

theorem nativeSameFOriginalClosedFibreWindow_toPair_right
    (eW : Spec A ≅ (W : Scheme)) :
    nativeSameFOriginalClosedFibreWindow_toPair f W a b ha hb eW ≫
        newPairRight (nativeSameFOriginalClosedFibreAtlasData f) a b =
      nativeSameFOriginalClosedFibreWindowLeg f W b hb :=
  newPairLift_right (nativeSameFOriginalClosedFibreAtlasData f) a b
    (nativeSameFOriginalClosedFibreWindowLeg f W a ha)
    (nativeSameFOriginalClosedFibreWindowLeg f W b hb)
    (nativeSameFOriginalClosedFibreWindowLeg_old_agrees f W a b ha hb eW)
    ((nativeSameFOriginalClosedFibreWindowLeg_toResidue f W a ha).trans
      (nativeSameFOriginalClosedFibreWindowLeg_toResidue f W b hb).symm)

#print axioms nativeSameFOriginalClosedFibreWindowLeg_toOld
#print axioms nativeSameFOriginalClosedFibreWindowLeg_toResidue
#print axioms nativeSameFOriginalClosedFibreWindow_toPair_left
#print axioms nativeSameFOriginalClosedFibreWindow_toPair_right
end HigherReconstruction.D5ActualAffine
end
