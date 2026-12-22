import HigherReconstruction.HHAngularGraphGround

/-! # A local sign test for CF Appendix A's ordered angle differences.
The algebraic one-form is unchanged by reversing both edge
difference vectors from target-minus-source into CF's order.
This does NOT identify the integration functional, the chart
orientation, or the graded graph enumeration.
-/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
universe u
variable {K : Type u} [Field K] {b m : ℕ}

theorem dArg_flip (z v : K × K) :
    dArg (-z) (-v) = dArg z v := by
  unfold dArg radius
  change ((-z.1)*(-v.2)-(-z.2)*(-v.1)) / ((-z.1)*(-z.1)+(-z.2)*(-z.2)) = _
  simp only [neg_mul_neg]

/-- CF writes arg(zₛ−zₜ)−arg(conj(zₛ)−zₜ). This is precisely
the same rational one-form on the chart in the bar compiler. -/
theorem form_in_CF_order (x h : Chart K b m) (i : Fin (b+1)) (t : Vertex b m) :
    form x h i t =
      dArg (aerial x i - point x t) (speed h i - tangent h t) -
      dArg (bar (aerial x i) - point x t) (bar (speed h i) - tangent h t) := by
  unfold form
  rw [← neg_sub (aerial x i), ← neg_sub (speed h i),
    ← neg_sub (bar (aerial x i)), ← neg_sub (bar (speed h i))]
  simp only [dArg_flip]

#print axioms dArg_flip
#print axioms form_in_CF_order
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

