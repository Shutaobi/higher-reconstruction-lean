import HigherReconstruction.DiagonalSection31CFAffineAngleDrift31

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

universe z
variable {K : Type z} [Field K]

private theorem cf31AffineVelocity_drift_conjugate (a t da dt : K) (ht : t ≠ 0)
    (p : K × K) :
    cf31AffinePoint da dt p =
      cf31AffinePoint (da-(dt/t)*a) (dt/t) (cf31AffinePoint a t p) := by
  have ht' : (dt/t)*t = dt := div_mul_cancel₀ dt ht
  apply Prod.ext
  · change dt*p.1+da = (dt/t)*(t*p.1+a)+(da-(dt/t)*a)
    rw [mul_add, ← mul_assoc (dt/t) t p.1, ht']
    ring
  · change dt*p.2 = (dt/t)*(t*p.2)
    rw [← mul_assoc (dt/t) t p.2, ht']

/-- Exact tangent formula for the same time-dependent affine chart
change. This proves that a varying anchor introduces no angular term.
Here da and dt are the first derivatives of the common parameters. -/
theorem cf31PairAngle_moving_affine31 (a t da dt : K) (ht : t ≠ 0)
    (p q vp vq : K × K) :
    cf31PairAngle (cf31AffinePoint a t p) (cf31AffinePoint a t q)
      (cf31AffineVelocity t vp + cf31AffinePoint da dt p)
      (cf31AffineVelocity t vq + cf31AffinePoint da dt q) =
        cf31PairAngle p q vp vq := by
  rw [cf31AffineVelocity_drift_conjugate a t da dt ht p,
    cf31AffineVelocity_drift_conjugate a t da dt ht q,
    cf31PairAngle_affine_drift31, cf31PairAngle_affine_invariant a t ht]

#print axioms cf31PairAngle_moving_affine31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
