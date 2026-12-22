import HigherReconstruction.DiagonalSection31CFAffineAngle31

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

universe z
variable {K : Type z} [Field K]

private theorem cf31DArg_add_velocity (z v w : K × K) :
    dArg z (v+w) = dArg z v + dArg z w := by
  rcases z with ⟨x,y⟩
  rcases v with ⟨u,v⟩
  rcases w with ⟨a,b⟩
  change (x*(v+b) - y*(u+a))/(x*x+y*y) =
    (x*v-y*u)/(x*x+y*y) + (x*b-y*a)/(x*x+y*y)
  rw [← add_div]
  congr 1
  ring

private theorem cf31Reflect_add (z w : K × K) : bar (z+w) = bar z + bar w := by
  rcases z with ⟨x,y⟩
  rcases w with ⟨a,b⟩
  change (x+a,-(y+b)) = (x+a,(-y)+(-b))
  rw [neg_add]

private theorem cf31AffineVelocity_difference_at (a t : K) (p q vp vq : K × K) :
    (vp + cf31AffinePoint a t p) - (vq + cf31AffinePoint a t q) =
      (vp - vq) + cf31AffineVelocity t (p-q) := by
  calc
    _ = (vp-vq) + (cf31AffinePoint a t p - cf31AffinePoint a t q) := by abel
    _ = _ := by rw [cf31AffinePoint_sub]

/-- A common infinitesimal translation plus dilation is horizontal for
the printed angle difference. Both the direct and reflected arguments
use the same native radial cancellation. -/
theorem cf31PairAngle_affine_drift31 (a t : K) (p q vp vq : K × K) :
    cf31PairAngle p q (vp+cf31AffinePoint a t p) (vq+cf31AffinePoint a t q) =
      cf31PairAngle p q vp vq := by
  unfold cf31PairAngle
  simp only [cf31Reflect_add, cf31AffinePoint_reflect, cf31AffineVelocity_difference_at,
    cf31DArg_add_velocity, cf31AffineVelocity, InteriorFace.radial_zero, add_zero]

#print axioms cf31PairAngle_affine_drift31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
