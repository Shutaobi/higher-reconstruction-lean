import HigherReconstruction.HRMarkedCFRealFactorPointFaithful31
import HigherReconstruction.HRMarkedCFRealActualNearOriginalPairs31

/-! The first true outside aerial can be chosen as the parent's
fixed i along its whole literal positive collar, with zero tangent.
This is the original surviving outside vertex, not an extra point
introduced to define a different compactification. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 145000

def cfRealNearOuterAerialAnchor31 (ho : 0<b+1-F.aerials.card) : Fin (b+1) :=
  ((cfActualRealFaceLabels31 F).oa ⟨0,ho⟩).val

theorem cfRealActualOuterAerialTag31 (i : Fin (b+1-F.aerials.card)) :
    cfRealInsertionTag31 F (cfActualRealFaceLabels31 F)
        (.inl (((cfActualRealFaceLabels31 F).oa i).val)) = .inr (.inl i) := by
  have w : ¬inside F.aerials F.grounds (.inl (((cfActualRealFaceLabels31 F).oa i).val)) :=
    ((cfActualRealFaceLabels31 F).oa i).property
  rw [cfRealInsertionTag31,dif_neg w,cfDecodeOutsideTarget31,dif_neg w]
  change Sum.inr (Sum.inl ((cfActualRealFaceLabels31 F).oa.symm
    ((cfActualRealFaceLabels31 F).oa i))) = Sum.inr (Sum.inl i)
  rw [Equiv.symm_apply_apply]

variable (h : F.Clean) (x : (cfRealNearInner31 F h).X (K:=K))
  (y : (cfRealNearOuter31 F h).X (K:=K))

theorem cfRealNearOuterAerialAnchor_pair31 (ho : 0<b+1-F.aerials.card) (s ds : K)
    (j : Option (cfRealNearInner31 F h).Axis) (l : Option (cfRealNearOuter31 F h).Axis) :
    cfRealNearDirectionPair31 F h x y s ds j l (.inl (cfRealNearOuterAerialAnchor31 F ho)) =
      (((0,1),0) : CFRealPointDirection31 K) := by
  have ht : cfRealInsertionTag31 F (cfActualRealFaceLabels31 F)
      (.inl (cfRealNearOuterAerialAnchor31 F ho)) = .inr (.inl ⟨0,ho⟩) :=
    cfRealActualOuterAerialTag31 F ⟨0,ho⟩
  unfold cfRealNearDirectionPair31 cfRealInsertPair31
  rw [ht]
  exact cfRealFactorFirstAirDirectional31 (cfRealNearOuter31 F h) ho y l

#print axioms cfRealActualOuterAerialTag31
#print axioms cfRealNearOuterAerialAnchor_pair31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
