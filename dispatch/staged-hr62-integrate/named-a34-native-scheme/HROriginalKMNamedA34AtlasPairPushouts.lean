import HROriginalKMNamedA34AtlasEquiv
import D5GeoKMNamedNativePivot34OverlapBaseChange

/-! Transport the two independently checked named A₃/A₄ overlap
pushouts to the literal ordered pair rings already used by the six-chart
atlas. Both canonical old reads are retained under this reindexing. -/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMNamedA34AtlasPairPushouts

open W4Universal UniversalResidual W4NativeSpecialization
open HROriginalSecondPivotBands HROriginalKMNamedA34AtlasReindex HROriginalKMNamedA34AtlasEquiv
universe u

private theorem a34_reindex_pushout_left {A B C D E : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing E]
    (e : E ≃+* B) (q : A →+* E) (l : A →+* B) (s : A →+* C)
    (f : B →+* D) (g : C →+* D)
    (h : IsPushout (CommRingCat.ofHom l) (CommRingCat.ofHom s) (CommRingCat.ofHom f) (CommRingCat.ofHom g))
    (hq : e.toRingHom.comp q = l) :
    IsPushout (CommRingCat.ofHom q) (CommRingCat.ofHom s)
      (CommRingCat.ofHom (f.comp e.toRingHom)) (CommRingCat.ofHom g) := by
  refine h.of_iso (Iso.refl _) e.symm.toCommRingCatIso (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change e.symm (l x) = q x
    have hx : e (q x) = l x := DFunLike.congr_fun hq x
    rw [← hx, RingEquiv.symm_apply_apply]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.comp_id]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    change f y = f (e (e.symm y))
    rw [RingEquiv.apply_symm_apply]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

def namedA34ThirdPairFromOldV : OldVChart K →+* SwitchedPivot K 2 (slotBand 2 3) :=
  (openSwitchedPivot K 2 (slotBand 2 3)).comp (oldToResidual K 2)

def namedA34FourthPairFromOldV : OldVChart K →+* SwitchedPivot K 3 (slotBand 3 2) :=
  (openSwitchedPivot K 3 (slotBand 3 2)).comp (oldToResidual K 3)

def namedA34ThirdAtlasPairRead : SwitchedPivot K 2 (slotBand 2 3) →+* ThirdNextOpen c i :=
  (namedA34SpecializeThird c i).comp (namedA34ThirdAtlasRead K)

def namedA34FourthAtlasPairRead : SwitchedPivot K 3 (slotBand 3 2) →+* FourthPreviousOpen c i :=
  (namedA34SpecializeFourth c i).comp (namedA34FourthAtlasRead K)

theorem namedA34ThirdAtlasPair_isPushout :
    IsPushout (CommRingCat.ofHom (namedA34ThirdPairFromOldV (K := K)))
      (CommRingCat.ofHom (w4OldNative c i))
      (CommRingCat.ofHom (namedA34ThirdAtlasPairRead c i)) (CommRingCat.ofHom (two34Coeff c i)) :=
  a34_reindex_pushout_left (namedA34ThirdAtlasEquiv K) (namedA34ThirdPairFromOldV (K := K))
    (universalSwitchedOldBase K 2 NamedNativeA34Slots) (w4OldNative c i)
    (namedA34SpecializeThird c i) (two34Coeff c i)
    (namedA34ThirdBaseChange_isPushout c i) (namedA34ThirdAtlasEquiv_old K)

theorem namedA34FourthAtlasPair_isPushout :
    IsPushout (CommRingCat.ofHom (namedA34FourthPairFromOldV (K := K)))
      (CommRingCat.ofHom (w4OldNative c i))
      (CommRingCat.ofHom (namedA34FourthAtlasPairRead c i)) (CommRingCat.ofHom (three34Coeff c i)) :=
  a34_reindex_pushout_left (namedA34FourthAtlasEquiv K) (namedA34FourthPairFromOldV (K := K))
    (universalSwitchedOldBase K 3 NamedNativeA34Slots) (w4OldNative c i)
    (namedA34SpecializeFourth c i) (three34Coeff c i)
    (namedA34FourthBaseChange_isPushout c i) (namedA34FourthAtlasEquiv_old K)

#print axioms namedA34ThirdAtlasPair_isPushout
#print axioms namedA34FourthAtlasPair_isPushout

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMNamedA34AtlasPairPushouts
