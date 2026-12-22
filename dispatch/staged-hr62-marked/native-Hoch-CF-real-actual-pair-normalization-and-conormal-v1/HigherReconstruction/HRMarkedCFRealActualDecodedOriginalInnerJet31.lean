import HigherReconstruction.HRMarkedCFRealActualCollarNormalJetRead31
import HigherReconstruction.HRMarkedCFRealActualInnerJetInsertedVertex31
import HigherReconstruction.HRMarkedCFRealActualDecodedPairGauge31

/-! Connect the canonical real-face point/jet decoder to the exact
original parent insertion in every selected factor direction.
This recovers the actual normalized inner shape and tangential jet
from the very same labels and the true nonzero normal. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1450000

theorem cfRealNearCenterScalePair_original31 (s ds : K)
    (j : Option (cfRealNearInner31 F h).Axis) (l : Option (cfRealNearOuter31 F h).Axis) :
    let q := cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) y l
      (cfRealOuterMark31 F (cfActualRealFaceLabels31 F))
    cfRealNearCenterScalePair31 F h (fun v => cfRealNearDirectionPair31 F h x y s ds j l v) =
      ((cfRealNearCenter31 F h y,s),(q.2.1,ds)) := by
  apply Prod.ext
  · have e : (fun v => (cfRealNearDirectionPair31 F h x y s ds j l v).1) =
        cfRealNearParentPoint31 F h x y s :=
      funext fun v => cfRealNearDirectionPair_point31 F h x y s ds j l v
    exact (congrArg (cfRealNearCenterScale31 F h) e).trans (cfRealNearCenterScale_read31 F h x y s)
  · exact cfRealNearCenterScaleJet_read31 F h x y s ds j l

theorem cfRealNearActualInnerDecodedJet31 (s ds : K) (hs : s ≠ 0)
    (j : Option (cfRealNearInner31 F h).Axis) (l : Option (cfRealNearOuter31 F h).Axis)
    (v : CFRealInnerVertex31 F) :
    let Q := fun w => cfRealNearDirectionPair31 F h x y s ds j l w
    let c := cfRealNearCenterScalePair31 F h Q
    cfRealAffineNormalizePair31 c.1.1 c.1.2 c.2.1 c.2.2 (Q (cfRealNearInnerOriginalVertex31 F v)) =
      cfRealFactorDirectionalPair31 (cfRealNearInner31 F h) x j v := by
  let q := cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) y l
    (cfRealOuterMark31 F (cfActualRealFaceLabels31 F))
  let Q := fun w => cfRealNearDirectionPair31 F h x y s ds j l w
  let c := cfRealNearCenterScalePair31 F h Q
  change cfRealAffineNormalizePair31 c.1.1 c.1.2 c.2.1 c.2.2 (Q (cfRealNearInnerOriginalVertex31 F v)) = _
  have ec : c = ((cfRealNearCenter31 F h y,s),(q.2.1,ds)) := cfRealNearCenterScalePair_original31 F h x y s ds j l
  have ep : Q (cfRealNearInnerOriginalVertex31 F v) =
      cfRealApplyAffinePair31 (cfRealNearCenter31 F h y) s q.2.1 ds
        (cfRealFactorDirectionalPair31 (cfRealNearInner31 F h) x j v) :=
    cfRealNearInnerOriginalInsertedPair31 F h x y s ds j l v
  rw [ec,ep]
  exact cfRealAffinePair_normalize_restore31 (cfRealNearCenter31 F h y) s q.2.1 ds hs _

#print axioms cfRealNearCenterScalePair_original31
#print axioms cfRealNearActualInnerDecodedJet31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
