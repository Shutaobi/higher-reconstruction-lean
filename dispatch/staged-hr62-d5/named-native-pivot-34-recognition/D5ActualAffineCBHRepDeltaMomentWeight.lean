import D5ActualAffineCBHRepDeltaTestPoint

/-! Homogeneity of the original signed equations: arrows have
weight one and scalar moment parameters have weight two. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat)
open Edge

universe u v
variable {S : Type v} [CommRing S]

private theorem arrowScale_mul (r : S) (M N : Mat S) :
    (r • M) * (r • N) = (r * r) • (M * N) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

theorem momentForm_arrowScale (a : Arrow → Mat S) (r : S) (v : Option V) :
    momentForm (fun j => r • a j) v = (r * r) • momentForm a v := by
  rcases v with _ | i
  · exact arrowScale_mul r _ _
  · fin_cases i
    · exact arrowScale_mul r _ _
    · change (r • a (.finite u₂)) * (r • a (.finite v₂)) -
          (r • a (.finite v₁)) * (r • a (.finite u₁)) - (r • a .back) * (r • a .out) =
        (r * r) • (a (.finite u₂) * a (.finite v₂) -
          a (.finite v₁) * a (.finite u₁) - a .back * a .out)
      simp only [arrowScale_mul, smul_sub]
    · change (r • a (.finite Edge.plus)) * (r • a (.finite qplus)) +
          (r • a (.finite Edge.minus)) * (r • a (.finite qminus)) - (r • a (.finite v₂)) * (r • a (.finite u₂)) =
        (r * r) • (a (.finite Edge.plus) * a (.finite qplus) +
          a (.finite Edge.minus) * a (.finite qminus) - a (.finite v₂) * a (.finite u₂))
      simp only [arrowScale_mul, smul_sub, smul_add]
    · change -((r • a (.finite qplus)) * (r • a (.finite Edge.plus))) =
        (r * r) • (-(a (.finite qplus) * a (.finite Edge.plus)))
      simp only [arrowScale_mul, smul_neg]
    · change -((r • a (.finite qminus)) * (r • a (.finite Edge.minus))) =
        (r * r) • (-(a (.finite qminus) * a (.finite Edge.minus)))
      simp only [arrowScale_mul, smul_neg]

variable {R : Type u} [CommRing R] [Algebra R S] {lam mu : Option V → R}

def scaleArrowsTestPoint (x : TestPoint lam S) (r : S)
    (h : ∀ j, algebraMap R S (mu j) = (r * r) * algebraMap R S (lam j)) :
    TestPoint mu S where
  arrow a := r • x.arrow a
  block a := by
    constructor
    · rw [mul_smul_comm, (x.block a).1]
    · rw [smul_mul_assoc, (x.block a).2]
  moment j := by
    rw [momentForm_arrowScale, x.moment, smul_smul, h j]

theorem scaleArrowsTestPoint_read (x : TestPoint lam S) (r : S)
    (h : ∀ j, algebraMap R S (mu j) = (r * r) * algebraMap R S (lam j)) (a : Arrow) :
    (scaleArrowsTestPoint x r h).arrow a = r • x.arrow a :=
  rfl

#print axioms momentForm_arrowScale
#print axioms scaleArrowsTestPoint_read
end UniversalDelta
