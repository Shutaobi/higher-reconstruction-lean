import HROriginalKMOriginalCompletedRelativeChartPushout

/-! The unique comparison with any candidate that actually represents
the same completed wire pushout. The comparison reads back both
original generators and respects the actual relative tensor map.
All pushout hypotheses of the specific named charts are supplied by
their independent ring presentations, not by this comparison. -/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartCanonicalIso

open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcChartFunctor
open HROriginalKMOriginalCompletedChartPushoutOverWire HROriginalKMOriginalCompletedRelativeChartPushout
universe u

private def sameCategoricalRingPushoutIso {R A B X Y : CommRingCat.{u}}
    {f : R ⟶ A} {g : R ⟶ B} {l : A ⟶ X} {r : B ⟶ X} {l' : A ⟶ Y} {r' : B ⟶ Y}
    (h : IsPushout f g l r) (h' : IsPushout f g l' r') : X ≅ Y where
  hom := h.desc l' r' h'.w
  inv := h'.desc l r h.w
  hom_inv_id := by
    apply h.hom_ext
    · rw [← Category.assoc, h.inl_desc, h'.inl_desc, Category.comp_id]
    · rw [← Category.assoc, h.inr_desc, h'.inr_desc, Category.comp_id]
  inv_hom_id := by
    apply h'.hom_ext
    · rw [← Category.assoc, h'.inl_desc, h.inl_desc, Category.comp_id]
    · rw [← Category.assoc, h'.inr_desc, h.inr_desc, Category.comp_id]

variable {K E N : Type u} [Field K] [CharZero K] [CommRing E] [CommRing N]
variable (c : K) (q : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E)
variable (i : K) (hi : i ^ 2 = -1)
variable (p : E →+* N) (m : Local.BaseRing c →+* N)
variable (P : IsPushout (CommRingCat.ofHom q) (CommRingCat.ofHom (wireToActualCompletedTarget c i hi))
    (CommRingCat.ofHom p) (CommRingCat.ofHom m))

def originalCompletedChartCanonicalIso : CommRingCat.of (secondCompletedArcTensor c q i hi) ≅ CommRingCat.of N :=
  sameCategoricalRingPushoutIso (originalChart_completed_overWire_isPushout c q i hi) P

theorem originalCompletedChartCanonicalIso_old :
    CommRingCat.ofHom (originalChartReadIntoCompletion c q i hi) ≫
      (originalCompletedChartCanonicalIso c q i hi p m P).hom = CommRingCat.ofHom p :=
  (originalChart_completed_overWire_isPushout c q i hi).inl_desc (CommRingCat.ofHom p) (CommRingCat.ofHom m) P.w

theorem originalCompletedChartCanonicalIso_completed :
    CommRingCat.ofHom (completedTargetToSecondArcTensor c q i hi) ≫
      (originalCompletedChartCanonicalIso c q i hi p m P).hom = CommRingCat.ofHom m :=
  (originalChart_completed_overWire_isPushout c q i hi).inr_desc (CommRingCat.ofHom p) (CommRingCat.ofHom m) P.w

variable {F N' : Type u} [CommRing F] [CommRing N']
variable (q' : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* F)
variable (a : E →+* F) (ha : a.comp q = q')
variable (p' : F →+* N') (m' : Local.BaseRing c →+* N')
variable (P' : IsPushout (CommRingCat.ofHom q') (CommRingCat.ofHom (wireToActualCompletedTarget c i hi))
    (CommRingCat.ofHom p') (CommRingCat.ofHom m'))
variable (v : N →+* N')

theorem originalCompletedChartCanonicalIso_natural
    (hold : v.comp p = p'.comp a) (hbase : v.comp m = m') :
    (originalCompletedChartCanonicalIso c q i hi p m P).hom ≫ CommRingCat.ofHom v =
      CommRingCat.ofHom (originalChart_secondArcMap c q q' a ha i hi) ≫
        (originalCompletedChartCanonicalIso c q' i hi p' m' P').hom := by
  have old_read :
      CommRingCat.ofHom (originalChartReadIntoCompletion c q i hi) ≫
          CommRingCat.ofHom (originalChart_secondArcMap c q q' a ha i hi) =
        CommRingCat.ofHom a ≫ CommRingCat.ofHom (originalChartReadIntoCompletion c q' i hi) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (originalCompletedChartMap_reads_original c q q' a ha i hi)
  have base_read :
      CommRingCat.ofHom (completedTargetToSecondArcTensor c q i hi) ≫
          CommRingCat.ofHom (originalChart_secondArcMap c q q' a ha i hi) =
        CommRingCat.ofHom (completedTargetToSecondArcTensor c q' i hi) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (originalChart_secondArcMap_reads_completed_target c q q' a ha i hi)
  apply (originalChart_completed_overWire_isPushout c q i hi).hom_ext
  · rw [← Category.assoc, originalCompletedChartCanonicalIso_old,
      ← Category.assoc, old_read, Category.assoc, originalCompletedChartCanonicalIso_old]
    exact congrArg CommRingCat.ofHom hold
  · rw [← Category.assoc, originalCompletedChartCanonicalIso_completed,
      ← Category.assoc, base_read, originalCompletedChartCanonicalIso_completed]
    exact congrArg CommRingCat.ofHom hbase

#print axioms originalCompletedChartCanonicalIso_old
#print axioms originalCompletedChartCanonicalIso_completed
#print axioms originalCompletedChartCanonicalIso_natural

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartCanonicalIso
