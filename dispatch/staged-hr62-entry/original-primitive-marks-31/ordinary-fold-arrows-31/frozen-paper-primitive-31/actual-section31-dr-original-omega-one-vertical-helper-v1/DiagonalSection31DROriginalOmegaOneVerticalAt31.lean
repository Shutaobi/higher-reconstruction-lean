import HigherReconstruction.DiagonalSection31DROriginalOmegaOneCompletedWires31

/-! In exterior degree one the installed vertical operation reads the
derivative of the degree-zero polynomial wire. Work over the same
abstract tower rather than expanding any coefficient quotient. -/
noncomputable section
namespace HigherReconstruction.HRForms
open OddRoof.DiscChart.Weight (χ)
open scoped TensorProduct

namespace Line
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

theorem polyPiece_lTensor_subtype31 (x : V ⊗[k] Polynomial k) :
    (piece k 1 0).subtype.lTensor V ((polyPiece31 k).lTensor V x) =
      (poly31 k).toLinearMap.lTensor V x := by
  have h : (piece k 1 0).subtype.comp (polyPiece31 k) = (poly31 k).toLinearMap := by
    apply LinearMap.ext
    intro p
    rfl
  rw [← LinearMap.lTensor_comp_apply, h]

#print axioms polyPiece_lTensor_subtype31
end Line

namespace Ops
variable {k : Type} [Field k] [CharZero k] (A : Ops k)

theorem omegaWireCoords_verticalAt31
    (z : (A.D 1).omegaOldWire31 × (A.D 0).omegaOldWire31) (m : ℕ) :
    (A.vertical (A.omegaWireCoords31 z) 1).val m =
      (Line.dpoly31 k).lTensor ((A.D 1).G m)
        (Polynomial.derivative.lTensor ((A.D 1).G m) (z.1.val m)) := by
  let X : A.Zero 1 := A.omegaWireCoords31 z
  let V := (A.D 1).G m
  have hread : (A.read X 0).val m = (Line.poly31 k).toLinearMap.lTensor V (z.1.val m) := by
    change (piece k 1 0).subtype.lTensor V ((X 0).val m) = _
    have hwire : (X 0).val m = (Line.polyPiece31 k).lTensor V (z.1.val m) :=
      A.omegaWireCoords_even_at31 z m
    rw [hwire]
    exact Line.polyPiece_lTensor_subtype31 (z.1.val m)
  have hχ : χ k (0:ℤ) = 1 := by simp [χ]
  change χ k (0:ℤ) • (d k 1).lTensor V ((A.read X 0).val m) = _
  rw [hχ, one_smul, hread]
  exact Line.vertical_even_tensor31 (z.1.val m)

#print axioms omegaWireCoords_verticalAt31
end Ops
end HigherReconstruction.HRForms
end
