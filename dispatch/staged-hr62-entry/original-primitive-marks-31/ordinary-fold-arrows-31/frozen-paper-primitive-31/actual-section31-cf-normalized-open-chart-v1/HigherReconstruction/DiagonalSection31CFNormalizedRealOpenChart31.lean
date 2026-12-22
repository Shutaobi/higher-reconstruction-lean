import HigherReconstruction.DiagonalSection31CFNormalizedRealSlots31

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.CF31RawRealConfiguration

variable {b n : ℕ} (p : CF31RawRealConfiguration b n)

private theorem pointNormalizer_injective31 {a : ℝ × ℝ} (ha : a.2 ≠ 0) :
    Function.Injective (cf31NormalizePoint a) := by
  have ht : a.2⁻¹ ≠ 0 := inv_ne_zero ha
  intro x y e
  apply Prod.ext
  · have h := congrArg Prod.fst e
    change a.2⁻¹*x.1 + (-a.1/a.2) = a.2⁻¹*y.1 + (-a.1/a.2) at h
    exact mul_left_cancel₀ ht (add_right_cancel h)
  · have h := congrArg Prod.snd e
    change a.2⁻¹ * x.2 = a.2⁻¹ * y.2 at h
    exact mul_left_cancel₀ ht h

/-- The normalized coordinates give a point of the exact frozen
OpenChart. This proves the admissibility of the comparison, not the
existence or convergence of any compactification integral. -/
def normalizedOpenChart : OpenChart ℝ b n := by
  refine ⟨p.normalizedSlots,?_,?_,?_⟩
  · intro i
    rw [p.normalizedSlots_aerial i]
    change 0 < (p.aerials 0).2⁻¹ * (p.aerials i).2
    exact mul_pos (inv_pos.mpr (p.positive 0)) (p.positive i)
  · intro i j e
    rw [p.normalizedSlots_aerial i, p.normalizedSlots_aerial j] at e
    exact p.distinct (pointNormalizer_injective31 (p.positive 0).ne' e)
  · intro i j h
    change (p.aerials 0).2⁻¹ * p.grounds i + (-(p.aerials 0).1 / (p.aerials 0).2) <
      (p.aerials 0).2⁻¹ * p.grounds j + (-(p.aerials 0).1 / (p.aerials 0).2)
    exact add_lt_add_right (mul_lt_mul_of_pos_left (p.ordered h)
      (inv_pos.mpr (p.positive 0))) _

theorem normalizedOpenChart_aerial (i : Fin (b+1)) :
    aerial p.normalizedOpenChart.val i = cf31NormalizePoint (p.aerials 0) (p.aerials i) :=
  p.normalizedSlots_aerial i

theorem normalizedOpenChart_point (i : Vertex b n) :
    point p.normalizedOpenChart.val i =
      cf31NormalizePoint (p.aerials 0) (Sum.elim p.aerials (fun j => (p.grounds j, 0)) i) :=
  p.normalizedSlots_point i

#print axioms normalizedOpenChart
#print axioms normalizedOpenChart_aerial
#print axioms normalizedOpenChart_point
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.CF31RawRealConfiguration
end
