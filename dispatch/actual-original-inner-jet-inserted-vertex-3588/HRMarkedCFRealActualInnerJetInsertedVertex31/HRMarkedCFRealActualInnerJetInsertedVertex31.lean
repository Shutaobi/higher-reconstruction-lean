import HigherReconstruction.HRMarkedCFRealActualCollarInnerRead31

/-! Every original selected inner vertex, not only the anchor, reads
the identical affine insertion of that factor's actual point and
velocity. The actual exterior mark is the inserted centre. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1250000

theorem cfRealNearInnerOriginalInsertedPair31 (s ds : K)
    (j : Option (cfRealNearInner31 F h).Axis) (l : Option (cfRealNearOuter31 F h).Axis)
    (v : CFRealInnerVertex31 F) :
    let q := cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) y l
      (cfRealOuterMark31 F (cfActualRealFaceLabels31 F))
    cfRealNearDirectionPair31 F h x y s ds j l (cfRealNearInnerOriginalVertex31 F v) =
      cfRealApplyAffinePair31 (cfRealNearCenter31 F h y) s q.2.1 ds
        (cfRealFactorDirectionalPair31 (cfRealNearInner31 F h) x j v) := by
  unfold cfRealNearDirectionPair31 cfRealInsertPair31
  rw [cfRealNearInnerOriginalTag31 F v]
  rfl

#print axioms cfRealNearInnerOriginalInsertedPair31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
