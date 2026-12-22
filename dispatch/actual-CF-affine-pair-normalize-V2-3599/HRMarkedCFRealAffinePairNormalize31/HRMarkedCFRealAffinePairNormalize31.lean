import HigherReconstruction.HRMarkedCFRealOriginalInsertionPairs31

/-! Recover both true coordinates and their tangent from the original
CF insertion, at nonzero normal. The same quotient-rule correction
is used in both directions, not an independently chosen tangent. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open scoped Classical
universe z
variable {K : Type z} [Field K]
set_option maxHeartbeats 1200000

def cfRealAffineNormalizePair31 (a s da ds : K) (p : CFRealPointDirection31 K) :
    CFRealPointDirection31 K :=
  let q := cfAffinePointNormalize31 a s p.1
  (q,((p.2.1-da-ds*q.1)/s,(p.2.2-ds*q.2)/s))

theorem cfRealAffinePair_normalize_restore31 (a s da ds : K) (hs : s ≠ 0)
    (p : CFRealPointDirection31 K) :
    cfRealAffineNormalizePair31 a s da ds (cfRealApplyAffinePair31 a s da ds p) = p := by
  have hx : cfAffinePointNormalize31 a s (cfAffinePoint31 a s p.1) = p.1 :=
    cfAffine_normalize_restored31 a s hs p.1
  change (cfAffinePointNormalize31 a s (cfAffinePoint31 a s p.1),
      (((cfAffineVelocity31 da ds s p.1 p.2).1-da-ds*(cfAffinePointNormalize31 a s (cfAffinePoint31 a s p.1)).1)/s,
        ((cfAffineVelocity31 da ds s p.1 p.2).2-ds*(cfAffinePointNormalize31 a s (cfAffinePoint31 a s p.1)).2)/s)) = p
  rw [hx]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change (da+ds*p.1.1+s*p.2.1-da-ds*p.1.1)/s = p.2.1
      exact (div_eq_iff hs).mpr (by ring)
    · change (ds*p.1.2+s*p.2.2-ds*p.1.2)/s = p.2.2
      exact (div_eq_iff hs).mpr (by ring)

theorem cfRealAffinePair_restore_normalize31 (a s da ds : K) (hs : s ≠ 0)
    (p : CFRealPointDirection31 K) :
    cfRealApplyAffinePair31 a s da ds (cfRealAffineNormalizePair31 a s da ds p) = p := by
  let q := cfAffinePointNormalize31 a s p.1
  apply Prod.ext
  · exact cfAffine_restore_normalized31 a s hs p.1
  · apply Prod.ext
    · change da+ds*q.1+s*((p.2.1-da-ds*q.1)/s)=p.2.1
      rw [mul_comm s,div_mul_cancel₀ _ hs]
      ring
    · change ds*q.2+s*((p.2.2-ds*q.2)/s)=p.2.2
      rw [mul_comm s,div_mul_cancel₀ _ hs]
      ring

#print axioms cfRealAffinePair_normalize_restore31
#print axioms cfRealAffinePair_restore_normalize31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
