import HROriginalKMOriginalArcTensorPushouts
import HROriginalKMOriginalWireArcRingPushout

/-! The actual two-stage completed chart ring is a pushout over the
original wire contraction ring. This is cancellation against the
literal affine target pushout, then pasting along the stated adic map;
the result does not involve recomputing any graph closure. -/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire

open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcTensorPushouts
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcRingPushout HROriginalKMOriginalWireArcScalarSquare
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
universe u
variable {K E : Type u} [Field K] [CommRing E]
variable (c : K) (q : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E)
variable (i : K) (hi : i ^ 2 = -1)

theorem originalChart_arc_overWire_isPushout :
    IsPushout (CommRingCat.ofHom q) (CommRingCat.ofHom (wireToAffineArc c i hi))
      (CommRingCat.ofHom (chartToFirstArcTensor c q))
      (CommRingCat.ofHom (affineTargetToFirstArc c q i hi)) := by
  have outer : IsPushout
      (CommRingCat.ofHom (originalBToSurface K) ≫ CommRingCat.ofHom q)
      (CommRingCat.ofHom (parameter c)) (CommRingCat.ofHom (chartToFirstArcTensor c q))
      (CommRingCat.ofHom (affineArcFromDisk c) ≫ CommRingCat.ofHom (affineTargetToFirstArc c q i hi)) := by
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, affineTargetToFirstArc_reads_disk]
    exact (originalChart_arc_ring_pushout c q).flip
  have square : CommRingCat.ofHom q ≫ CommRingCat.ofHom (chartToFirstArcTensor c q) =
      CommRingCat.ofHom (wireToAffineArc c i hi) ≫ CommRingCat.ofHom (affineTargetToFirstArc c q i hi) := by
    apply CommRingCat.hom_ext
    exact (affineTargetToFirstArc_reads_wire c q i hi).symm
  exact IsPushout.of_left outer square (originalArc_affine_ring_pushout c i hi)

variable [CharZero K]

def wireToActualCompletedTarget : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* Local.BaseRing c :=
  (morphism c).comp (wireToAffineArc c i hi)

def originalChartReadIntoCompletion : E →+* secondCompletedArcTensor c q i hi :=
  (firstArcToSecondArcTensor c q i hi).comp (chartToFirstArcTensor c q)

theorem originalChart_completed_overWire_isPushout :
    IsPushout (CommRingCat.ofHom q) (CommRingCat.ofHom (wireToActualCompletedTarget c i hi))
      (CommRingCat.ofHom (originalChartReadIntoCompletion c q i hi))
      (CommRingCat.ofHom (completedTargetToSecondArcTensor c q i hi)) := by
  have h := ((originalChart_arc_overWire_isPushout c q i hi).flip.paste_horiz
    (originalChart_completion_ring_pushout c q i hi)).flip
  simpa only [wireToActualCompletedTarget, originalChartReadIntoCompletion,
    ← CommRingCat.ofHom_comp] using h

#print axioms originalChart_arc_overWire_isPushout
#print axioms originalChart_completed_overWire_isPushout

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
