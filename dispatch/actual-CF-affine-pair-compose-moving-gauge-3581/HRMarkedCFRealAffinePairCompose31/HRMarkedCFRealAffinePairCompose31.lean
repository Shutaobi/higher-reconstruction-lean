import HigherReconstruction.HRMarkedCFRealOriginalInsertionPairs31

/-! Compose the very same CF point/velocity insertion in two moving
real-affine gauges. The product rule terms are retained, including
both derivatives of the scale. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open scoped Classical
universe z
variable {K : Type z} [Field K]
set_option maxHeartbeats 1100000

theorem cfRealAffinePair_compose31 (a s da ds b t db dt : K) (p : CFRealPointDirection31 K) :
    cfRealApplyAffinePair31 b t db dt (cfRealApplyAffinePair31 a s da ds p) =
      cfRealApplyAffinePair31 (b+t*a) (t*s) (db+dt*a+t*da) (dt*s+t*ds) p := by
  apply Prod.ext
  · apply Prod.ext <;> simp only [cfRealApplyAffinePair31,cfAffinePoint31] <;> ring
  · apply Prod.ext <;> simp only [cfRealApplyAffinePair31,cfAffinePoint31,cfAffineVelocity31] <;> ring

#print axioms cfRealAffinePair_compose31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
