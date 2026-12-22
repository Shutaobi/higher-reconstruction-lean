import HigherReconstruction.DiagonalSection31DROriginalOmegaOneVerticalAt31

/-! The degree-zero row of the very same installed Ω₁ curvature.
The two local reads use the original piece inclusion and the unique
(0,0) ordered term, on the same unmodified coefficient cut. -/
noncomputable section
namespace HigherReconstruction.HRForms.Ops
open scoped TensorProduct
variable {k : Type} [Field k] (A : Ops k)

theorem omegaOne_curvEvenCut_read31 (X : A.Zero 1) (m : ℕ) :
    (A.curv X 0).val m = (A.horizontal X 0).val m + (2:k)⁻¹ • (A.term X 0 0).val m := by
  let G := A.D (-(0:ℤ)+1+1)
  let proj := project (U:=Forms k 1) G.G G.down m
  change proj (A.horizontal X 0 + 0 + (2:k)⁻¹ • ∑ i : Fin 1, A.term X 0 i) =
    proj (A.horizontal X 0) + (2:k)⁻¹ • proj (A.term X 0 0)
  rw [add_zero, Fin.sum_univ_one, map_add, map_smul]

variable [CharZero k]

theorem omegaOne_readEvenCut31
    (z : (A.D 1).omegaOldWire31 × (A.D 0).omegaOldWire31) (m : ℕ) :
    (A.read (A.omegaWireCoords31 z) 0).val m =
      (Line.poly31 k).toLinearMap.lTensor ((A.D 1).G m) (z.1.val m) := by
  change (piece k 1 0).subtype.lTensor ((A.D 1).G m)
    ((A.omegaWireCoords31 z 0).val m) = _
  rw [A.omegaWireCoords_even_at31 z m]
  exact Line.polyPiece_lTensor_subtype31 (z.1.val m)

theorem omegaOne_termEvenCut31
    (z : (A.D 1).omegaOldWire31 × (A.D 0).omegaOldWire31) (m : ℕ) :
    let x := (Line.polyPiece31 k).lTensor ((A.D 1).G m) (z.1.val m)
    (A.term (A.omegaWireCoords31 z) 0 0).val m =
      binary 1 0 0 0 ((A.pair 0 0).raw m) x x := by
  intro x
  let X := A.omegaWireCoords31 z
  have h : (X 0).val m = x := A.omegaWireCoords_even_at31 z m
  change binary 1 0 0 0 ((A.pair 0 0).raw m) ((X 0).val m) ((X 0).val m) = _
  rw [h]

#print axioms omegaOne_curvEvenCut_read31
#print axioms omegaOne_readEvenCut31
#print axioms omegaOne_termEvenCut31
end HigherReconstruction.HRForms.Ops
end
