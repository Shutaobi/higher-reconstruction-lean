import HigherReconstruction.HRMarkedCFAffinePoint31

/-! Degree-one propagator descends through the literal CF positive affine
action, even along varying translation/scale. The extra radial tangent
is killed by the skew numerator of the same dArg. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Classical
universe z
variable {K : Type z} [Field K]
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 130000

def cfAffineVelocity31 (da ds s : K) (x v : K × K) : K × K :=
  (da+ds*x.1+s*v.1,ds*x.2+s*v.2)

theorem cfDArg_radialScale31 (s ds : K) (hs : s ≠ 0) (x v : K × K) :
    dArg (s • x) (ds • x + s • v) = dArg x v := by
  change ((s*x.1)*(ds*x.2+s*v.2) - (s*x.2)*(ds*x.1+s*v.1)) /
        ((s*x.1)*(s*x.1)+(s*x.2)*(s*x.2)) =
      (x.1*v.2-x.2*v.1)/(x.1*x.1+x.2*x.2)
  have hn : (s*x.1)*(ds*x.2+s*v.2) - (s*x.2)*(ds*x.1+s*v.1) =
      (s*s)*(x.1*v.2-x.2*v.1) := by ring
  have hd : (s*x.1)*(s*x.1)+(s*x.2)*(s*x.2) =
      (s*s)*(x.1*x.1+x.2*x.2) := by ring
  rw [hn,hd,mul_div_mul_left _ _ (mul_ne_zero hs hs)]

theorem cfAffinePoint_difference31 (a s : K) (x y : K × K) :
    cfAffinePoint31 a s x - cfAffinePoint31 a s y = s • (x-y) := by
  apply Prod.ext
  · change a+s*x.1-(a+s*y.1) = s*(x.1-y.1)
    ring
  · change s*x.2-s*y.2 = s*(x.2-y.2)
    ring

theorem cfAffineVelocity_difference31 (da ds s : K) (x y v w : K × K) :
    cfAffineVelocity31 da ds s x v - cfAffineVelocity31 da ds s y w =
      ds • (x-y) + s • (v-w) := by
  apply Prod.ext
  · change da+ds*x.1+s*v.1-(da+ds*y.1+s*w.1) = ds*(x.1-y.1)+s*(v.1-w.1)
    ring
  · change ds*x.2+s*v.2-(ds*y.2+s*w.2) = ds*(x.2-y.2)+s*(v.2-w.2)
    ring

theorem cfAffinePoint_bar31 (a s : K) (x : K × K) :
    bar (cfAffinePoint31 a s x) = cfAffinePoint31 a s (bar x) := by
  apply Prod.ext
  · rfl
  · change -(s*x.2) = s*(-x.2)
    rw [mul_neg]

theorem cfAffineVelocity_bar31 (da ds s : K) (x v : K × K) :
    bar (cfAffineVelocity31 da ds s x v) = cfAffineVelocity31 da ds s (bar x) (bar v) := by
  apply Prod.ext
  · rfl
  · change -(ds*x.2 + s*v.2) = ds*(-x.2) + s*(-v.2)
    ring

theorem cfAffinePropagator31 (a s da ds : K) (hs : s ≠ 0) (p q v w : K × K) :
    dArg (cfAffinePoint31 a s q - cfAffinePoint31 a s p)
        (cfAffineVelocity31 da ds s q w - cfAffineVelocity31 da ds s p v) -
      dArg (cfAffinePoint31 a s q - bar (cfAffinePoint31 a s p))
        (cfAffineVelocity31 da ds s q w - bar (cfAffineVelocity31 da ds s p v)) =
    dArg (q-p) (w-v) - dArg (q-bar p) (w-bar v) := by
  simp only [cfAffinePoint_bar31,cfAffineVelocity_bar31,cfAffinePoint_difference31,
    cfAffineVelocity_difference31,cfDArg_radialScale31 s ds hs]

#print axioms cfDArg_radialScale31
#print axioms cfAffinePropagator31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
