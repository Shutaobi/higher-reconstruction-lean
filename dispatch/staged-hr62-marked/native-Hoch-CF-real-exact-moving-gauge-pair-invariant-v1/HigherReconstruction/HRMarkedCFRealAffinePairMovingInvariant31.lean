import HigherReconstruction.HRMarkedCFRealAffinePairCompose31
import HigherReconstruction.HRMarkedCFRealAffinePairNormalize31

/-! The actual joint point/velocity of an inner factor is unchanged
by reanchoring a moving affine parent gauge, once its center and
normal are transformed by the actual product rule. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open scoped Classical
universe z
variable {K : Type z} [Field K]
set_option maxHeartbeats 1200000

theorem cfRealAffinePair_normalize_movingGauge31 (a s da ds b t db dt : K)
    (hs : s ≠ 0) (ht : t ≠ 0) (p : CFRealPointDirection31 K) :
    cfRealAffineNormalizePair31 (b+t*a) (t*s) (db+dt*a+t*da) (dt*s+t*ds)
      (cfRealApplyAffinePair31 b t db dt p) = cfRealAffineNormalizePair31 a s da ds p := by
  let q := cfRealAffineNormalizePair31 a s da ds p
  have e : cfRealApplyAffinePair31 a s da ds q = p := cfRealAffinePair_restore_normalize31 a s da ds hs p
  change cfRealAffineNormalizePair31 (b+t*a) (t*s) (db+dt*a+t*da) (dt*s+t*ds)
    (cfRealApplyAffinePair31 b t db dt p) = q
  rw [← e,cfRealAffinePair_compose31]
  exact cfRealAffinePair_normalize_restore31 _ _ _ _ (mul_ne_zero ht hs) q

#print axioms cfRealAffinePair_normalize_movingGauge31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
