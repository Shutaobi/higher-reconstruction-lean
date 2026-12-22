import HROriginalKMNamedA34SpecSpecialization
import HROriginalKMNamedA34AtlasReindex

/-! With the actual slot reindexing, both maps between adjacent principal
opens are the specialization of the exact Scheme gluing arrows, with the
two independent chart inclusions. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMNamedA34AtlasArrows

open W4Universal UniversalResidual
open HROriginalKMPrincipalRingScheme HROriginalKMNamedA34SpecOpens
open HROriginalKMNamedA34SpecSpecialization HROriginalKMNamedA34AtlasReindex
open HROriginalSecondVAtlasPairs HROriginalSecondPivotUnion
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

def namedA34ThirdToAtlas : namedA34ThirdOverlap c i ⟶ vAtlasPair K 2 3 :=
  namedA34PairThirdSpecialization c i ≫ exactSpecMap (namedA34ThirdAtlasRead K)

def namedA34FourthToAtlas : namedA34FourthOverlap c i ⟶ vAtlasPair K 3 2 :=
  namedA34PairFourthSpecialization c i ≫ exactSpecMap (namedA34FourthAtlasRead K)

theorem namedA34ThirdToAtlas_first :
    namedA34ThirdToAtlas c i ≫ vAtlasF K 2 3 =
      namedA34ThirdLeg c i ≫ namedA34ChartThirdSpecialization c i := by
  rw [namedA34ThirdToAtlas, Category.assoc, namedA34SpecThird_reads]
  congr 1
  simp only [vAtlasF, pivotOpen, exactSpecMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, namedA34ThirdAtlasRead_open]

theorem namedA34FourthToAtlas_first :
    namedA34FourthToAtlas c i ≫ vAtlasF K 3 2 =
      namedA34FourthLeg c i ≫ namedA34ChartFourthSpecialization c i := by
  rw [namedA34FourthToAtlas, Category.assoc, namedA34SpecFourth_reads]
  congr 1
  simp only [vAtlasF, pivotOpen, exactSpecMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, namedA34FourthAtlasRead_open]

variable [CharZero K]

theorem namedA34ThirdToAtlas_switch :
    namedA34ThirdToAtlas c i ≫ vAtlasT K 2 3 =
      (namedA34OverlapIso c i).inv ≫ namedA34FourthToAtlas c i := by
  have h : exactSpecMap (namedA34ThirdAtlasRead K) ≫ vAtlasT K 2 3 =
      exactSpecMap (universalNamedA34Transition K).symm.toRingHom ≫
        exactSpecMap (namedA34FourthAtlasRead K) := by
    simp only [exactSpecMap, vAtlasT, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      namedA34AtlasTransition34]
  rw [namedA34ThirdToAtlas, Category.assoc, h, ← Category.assoc,
    namedA34SpecTransition_commutes_reverse, Category.assoc, namedA34FourthToAtlas]

theorem namedA34FourthToAtlas_switch :
    namedA34FourthToAtlas c i ≫ vAtlasT K 3 2 =
      (namedA34OverlapIso c i).hom ≫ namedA34ThirdToAtlas c i := by
  have h : exactSpecMap (namedA34FourthAtlasRead K) ≫ vAtlasT K 3 2 =
      exactSpecMap (universalNamedA34Transition K).toRingHom ≫
        exactSpecMap (namedA34ThirdAtlasRead K) := by
    simp only [exactSpecMap, vAtlasT, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      namedA34AtlasTransition43]
  rw [namedA34FourthToAtlas, Category.assoc, h, ← Category.assoc,
    namedA34SpecTransition_commutes, Category.assoc, namedA34ThirdToAtlas]

theorem namedA34ThirdToAtlas_second :
    namedA34ThirdToAtlas c i ≫ vAtlasT K 2 3 ≫ vAtlasF K 3 2 =
      (namedA34OverlapIso c i).inv ≫ namedA34FourthLeg c i ≫ namedA34ChartFourthSpecialization c i := by
  rw [← Category.assoc, namedA34ThirdToAtlas_switch, Category.assoc, namedA34FourthToAtlas_first]

theorem namedA34FourthToAtlas_second :
    namedA34FourthToAtlas c i ≫ vAtlasT K 3 2 ≫ vAtlasF K 2 3 =
      (namedA34OverlapIso c i).hom ≫ namedA34ThirdLeg c i ≫ namedA34ChartThirdSpecialization c i := by
  rw [← Category.assoc, namedA34FourthToAtlas_switch, Category.assoc, namedA34ThirdToAtlas_first]

#print axioms namedA34ThirdToAtlas_first
#print axioms namedA34FourthToAtlas_first
#print axioms namedA34ThirdToAtlas_switch
#print axioms namedA34FourthToAtlas_switch
#print axioms namedA34ThirdToAtlas_second
#print axioms namedA34FourthToAtlas_second

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMNamedA34AtlasArrows
