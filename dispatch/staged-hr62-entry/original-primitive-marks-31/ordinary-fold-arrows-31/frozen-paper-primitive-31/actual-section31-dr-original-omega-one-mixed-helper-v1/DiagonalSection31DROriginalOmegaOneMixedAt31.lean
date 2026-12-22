import HigherReconstruction.DiagonalSection31DROriginalOmegaOneCompletedWires31

/-! The two mixed binary contributions at a fixed cut of the installed
one-simplex. The negative polynomial wire is the original Equiv.neg on
the compatible family, and uses only the tower's own instances. -/
noncomputable section
namespace HigherReconstruction.HRForms
open scoped TensorProduct

namespace Tower
variable {k : Type} [Field k]

def omegaSignedOddAt31 (G : Tower k) (y : G.omegaOldWire31) (m : ℕ) :
    G.G m ⊗[k] ↥(piece k 1 1) :=
  (Line.dpolyPiece31 k).lTensor (G.G m) ((Equiv.neg (G.Limit (Polynomial k)) y).val m)

#print axioms omegaSignedOddAt31
end Tower

namespace Ops
variable {k : Type} [Field k] [CharZero k] (A : Ops k)

theorem omegaWireCoords_signedOddAt31
    (z : (A.D 1).omegaOldWire31 × (A.D 0).omegaOldWire31) (m : ℕ) :
    (A.omegaWireCoords31 z 1).val m = (A.D 0).omegaSignedOddAt31 z.2 m := rfl

theorem omegaWireCoords_mixedAt31
    (z : (A.D 1).omegaOldWire31 × (A.D 0).omegaOldWire31) (m : ℕ) :
    let X := A.omegaWireCoords31 z
    let x₀ := (Line.polyPiece31 k).lTensor ((A.D 1).G m) (z.1.val m)
    let y₁ := (A.D 0).omegaSignedOddAt31 z.2 m
    (A.term X 1 0).val m = binary 1 (-1) 0 1 ((A.pair 0 (-1)).raw m) x₀ y₁ ∧
    (A.term X 1 1).val m = binary 1 0 1 0 ((A.pair (-1) 0).raw m) y₁ x₀ := by
  intro X x₀ y₁
  have h₀ : (X 0).val m = x₀ := A.omegaWireCoords_even_at31 z m
  have h₁ : (X 1).val m = y₁ := A.omegaWireCoords_signedOddAt31 z m
  constructor
  · change binary 1 (-1) 0 1 ((A.pair 0 (-1)).raw m) ((X 0).val m) ((X 1).val m) = _
    rw [h₀, h₁]
  · change binary 1 0 1 0 ((A.pair (-1) 0).raw m) ((X 1).val m) ((X 0).val m) = _
    rw [h₁, h₀]

#print axioms omegaWireCoords_signedOddAt31
#print axioms omegaWireCoords_mixedAt31
end Ops
end HigherReconstruction.HRForms
end
