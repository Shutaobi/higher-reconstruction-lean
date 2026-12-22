import HigherReconstruction.DiagonalSection31CFAffineAngle31
import HigherReconstruction.HRMarkedCFPrintedAngleRows31

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

universe z
variable {K : Type z} [Field K]

/-- The unique affine transform normalizing the first aerial vertex,
written on the original two coordinates (real position, height). -/
def cf31NormalizePoint (p₀ z : K × K) : K × K :=
  cf31AffinePoint (-p₀.1 / p₀.2) p₀.2⁻¹ z

theorem cf31NormalizePoint_anchor {p₀ : K × K} (h : p₀.2 ≠ 0) :
    cf31NormalizePoint p₀ p₀ = ((0 : K), (1 : K)) := by
  apply Prod.ext
  · change p₀.2⁻¹ * p₀.1 + (-p₀.1 / p₀.2) = 0
    rw [neg_div, div_eq_mul_inv, mul_comm p₀.2⁻¹ p₀.1, add_neg_cancel]
  · change p₀.2⁻¹ * p₀.2 = 1
    exact inv_mul_cancel₀ h

theorem cf31NormalizePoint_ground (p₀ : K × K) (s : K) :
    (cf31NormalizePoint p₀ (s, 0)).2 = 0 := by
  change p₀.2⁻¹ * 0 = 0
  exact mul_zero _

/-- On the normalized chart one reads the original (A.8) form.
If the original representative has anchor p₀, normalize all points
and tangent vectors by the *same* affine transformation. -/
theorem cf31PrintedAngle_same_normalized_coordinates {b n : ℕ}
    (x h : Chart K b n) (i : Fin (b+1)) (j : Vertex b n)
    {p₀ p q vp vq : K × K} (h₀ : p₀.2 ≠ 0)
    (hP : aerial x i = cf31NormalizePoint p₀ p)
    (hQ : point x j = cf31NormalizePoint p₀ q)
    (hVP : speed h i = cf31AffineVelocity p₀.2⁻¹ vp)
    (hVQ : tangent h j = cf31AffineVelocity p₀.2⁻¹ vq) :
    printedCFAngleForm31 x h i j = cf31PairAngle p q vp vq := by
  change cf31PairAngle (aerial x i) (point x j) (speed h i) (tangent h j) = _
  rw [hP, hQ, hVP, hVQ]
  exact cf31PairAngle_affine_invariant (-p₀.1 / p₀.2) p₀.2⁻¹ (inv_ne_zero h₀) p q vp vq

#print axioms cf31NormalizePoint_anchor
#print axioms cf31NormalizePoint_ground
#print axioms cf31PrintedAngle_same_normalized_coordinates
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
