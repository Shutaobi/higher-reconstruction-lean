import HigherReconstruction.HRMarkedCFRealActualCollarNormalGaugeCovariance31
import HigherReconstruction.HRMarkedCFRealAffinePairNormalize31

/-! The original same-label (centre, normal) decoder, on both point and
velocity, commutes with the genuine moving affine gauge, including
its inverse. A different choice of positive outside anchor may
therefore be used without changing the decoded inner jet. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
set_option maxHeartbeats 1350000

def cfRealNearCenterScalePair31 (Q : Vertex b m → CFRealPointDirection31 K) : CFRealPointDirection31 K :=
  (cfRealNearCenterScale31 F h (fun v => (Q v).1),cfRealNearCenterScale31 F h (fun v => (Q v).2))

theorem cfRealNearCenterScalePair_affine31 (a s da ds : K) (Q : Vertex b m → CFRealPointDirection31 K) :
    cfRealNearCenterScalePair31 F h (fun v => cfRealApplyAffinePair31 a s da ds (Q v)) =
      cfRealApplyAffinePair31 a s da ds (cfRealNearCenterScalePair31 F h Q) := by
  apply Prod.ext
  · exact cfRealNearCenterScale_affine31 F h a s (fun v => (Q v).1)
  · exact cfRealNearCenterScale_affineJet31 F h da ds s (fun v => (Q v).1) (fun v => (Q v).2)

theorem cfRealNearCenterScalePair_normalize31 (a s da ds : K) (hs : s ≠ 0)
    (Q : Vertex b m → CFRealPointDirection31 K) :
    cfRealNearCenterScalePair31 F h (fun v => cfRealAffineNormalizePair31 a s da ds (Q v)) =
      cfRealAffineNormalizePair31 a s da ds (cfRealNearCenterScalePair31 F h Q) := by
  have inv : Function.LeftInverse (cfRealAffineNormalizePair31 a s da ds)
      (cfRealApplyAffinePair31 a s da ds) := cfRealAffinePair_normalize_restore31 a s da ds hs
  apply inv.injective
  calc
    cfRealApplyAffinePair31 a s da ds
      (cfRealNearCenterScalePair31 F h (fun v => cfRealAffineNormalizePair31 a s da ds (Q v))) =
        cfRealNearCenterScalePair31 F h
          (fun v => cfRealApplyAffinePair31 a s da ds (cfRealAffineNormalizePair31 a s da ds (Q v))) :=
      (cfRealNearCenterScalePair_affine31 F h a s da ds
        (fun v => cfRealAffineNormalizePair31 a s da ds (Q v))).symm
    _ = cfRealNearCenterScalePair31 F h Q := by
      apply congrArg (cfRealNearCenterScalePair31 F h)
      exact funext fun v => cfRealAffinePair_restore_normalize31 a s da ds hs (Q v)
    _ = cfRealApplyAffinePair31 a s da ds
        (cfRealAffineNormalizePair31 a s da ds (cfRealNearCenterScalePair31 F h Q)) :=
      (cfRealAffinePair_restore_normalize31 a s da ds hs (cfRealNearCenterScalePair31 F h Q)).symm

#print axioms cfRealNearCenterScalePair_affine31
#print axioms cfRealNearCenterScalePair_normalize31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
