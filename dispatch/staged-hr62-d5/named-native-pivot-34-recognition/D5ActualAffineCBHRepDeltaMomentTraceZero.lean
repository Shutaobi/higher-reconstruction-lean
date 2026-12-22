import D5ActualAffineCBHRepDeltaMoment
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel

/-! The original δ moment law lands in the literal trace-zero
matrix space. This checks each signed term on arbitrary matrices. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat)
open Edge

universe u
variable {R : Type u} [CommRing R]

theorem momentForm_trace_zero (a : Arrow → Mat R) :
    Matrix.trace (momentForm a none) + Matrix.trace (momentForm a (some 0)) +
      Matrix.trace (momentForm a (some 1)) + Matrix.trace (momentForm a (some 2)) +
      Matrix.trace (momentForm a (some 3)) + Matrix.trace (momentForm a (some 4)) = 0 := by
  change Matrix.trace (a .out * a .back) + Matrix.trace (a (.finite u₁) * a (.finite v₁)) +
      Matrix.trace (a (.finite u₂) * a (.finite v₂) - a (.finite v₁) * a (.finite u₁) -
        a .back * a .out) +
      Matrix.trace (a (.finite Edge.plus) * a (.finite qplus) +
        a (.finite Edge.minus) * a (.finite qminus) - a (.finite v₂) * a (.finite u₂)) +
      Matrix.trace (-(a (.finite qplus) * a (.finite Edge.plus))) +
      Matrix.trace (-(a (.finite qminus) * a (.finite Edge.minus))) = 0
  have hz := Matrix.trace_mul_comm (a .back) (a .out)
  have h₁ := Matrix.trace_mul_comm (a (.finite v₁)) (a (.finite u₁))
  have h₂ := Matrix.trace_mul_comm (a (.finite v₂)) (a (.finite u₂))
  have hp := Matrix.trace_mul_comm (a (.finite qplus)) (a (.finite Edge.plus))
  have hn := Matrix.trace_mul_comm (a (.finite qminus)) (a (.finite Edge.minus))
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg, hz, h₁, h₂, hp, hn]
  abel

#print axioms momentForm_trace_zero
end UniversalDelta
