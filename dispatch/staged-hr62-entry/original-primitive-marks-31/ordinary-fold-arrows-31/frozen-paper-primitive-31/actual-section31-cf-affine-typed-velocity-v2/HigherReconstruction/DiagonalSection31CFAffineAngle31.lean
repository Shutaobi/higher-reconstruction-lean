import HigherReconstruction.DiagonalAngularFaceInterior

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

universe z
variable {K : Type z} [Field K]

/-- The positive affine action uses a real translation on the first
coordinate and the same nonzero scale on the two coordinates. -/
def cf31AffinePoint (a t : K) (v : K × K) : K × K :=
  (t * v.1 + a, t * v.2)

def cf31AffineVelocity (t : K) (v : K × K) : K × K :=
  (t * v.1, t * v.2)

theorem cf31AffinePoint_sub (a t : K) (z p : K × K) :
    cf31AffinePoint a t z - cf31AffinePoint a t p = cf31AffineVelocity t (z-p) := by
  rcases z with ⟨x,y⟩
  rcases p with ⟨u,v⟩
  apply Prod.ext
  · change (t*x+a) - (t*u+a) = t*(x-u)
    ring
  · change t*y-t*v = t*(y-v)
    ring

theorem cf31AffineVelocity_sub (t : K) (z p : K × K) :
    cf31AffineVelocity t z - cf31AffineVelocity t p = cf31AffineVelocity t (z-p) := by
  simpa only [cf31AffinePoint, cf31AffineVelocity, add_zero] using
    (cf31AffinePoint_sub 0 t z p)

theorem cf31AffinePoint_reflect (a t : K) (z : K × K) :
    bar (cf31AffinePoint a t z) = cf31AffinePoint a t (bar z) := by
  rcases z with ⟨x,y⟩
  change (t*x+a, -(t*y)) = (t*x+a, t*(-y))
  rw [mul_neg]

theorem cf31AffineVelocity_reflect (t : K) (z : K × K) :
    bar (cf31AffineVelocity t z) = cf31AffineVelocity t (bar z) := by
  rcases z with ⟨x,y⟩
  change (t*x, -(t*y)) = (t*x, t*(-y))
  rw [mul_neg]

/-- The source-minus-target convention is that of printed (A.8).
Both original angle differences, including reflection, are invariant.
This is about the differential form, not an unproved Stokes integral. -/
def cf31PairAngle (p q vp vq : K × K) : K :=
  dArg (p-q) (vp-vq) - dArg (bar p-q) (bar vp-vq)

theorem cf31PairAngle_affine_invariant (a t : K) (h : t ≠ 0)
    (p q vp vq : K × K) :
    cf31PairAngle (cf31AffinePoint a t p) (cf31AffinePoint a t q)
      (cf31AffineVelocity t vp) (cf31AffineVelocity t vq) = cf31PairAngle p q vp vq := by
  unfold cf31PairAngle
  rw [cf31AffinePoint_reflect, cf31AffineVelocity_reflect]
  rw [cf31AffinePoint_sub a t p q, cf31AffinePoint_sub a t (bar p) q,
    cf31AffineVelocity_sub t vp vq, cf31AffineVelocity_sub t (bar vp) vq]
  exact congrArg₂ (fun x y : K => x - y)
    (InteriorFace.common_scale (p-q) (vp-vq) h)
    (InteriorFace.common_scale (bar p-q) (bar vp-vq) h)

#print axioms cf31PairAngle_affine_invariant
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
