import HigherReconstruction.DiagonalSection31DROriginalOmegaOneEvenReads31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneCutEven31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneDualTensorDetect31
import HigherReconstruction.HRFormsSourceApply

/-! Original source Ω₁ curvature in exterior degree zero. The polynomial
bracket is the installed Schouten quotient at that cut. This is not the
Ω₀ scalar vertex curvature and retains all powers of the interval t. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativePolyOmegaOne_evenAt31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ) :
    let A := polyOps k o W
    let V := Weight.Trunc k I W 1 m
    let E := Weight.Trunc k I W 2 m
    (A.curv (A.omegaWireCoords31 z) 0).val m = 0 ↔
      (2:k)⁻¹ • (HigherReconstruction.OddRoof.CompletedInterval.bracket
        (k:=k) (V:=V) (U:=V) (W:=E) (DR.Vectors.op o k W 1 1 m)
        (z.1.val m) (z.1.val m) : E ⊗[k] Polynomial k) = 0 := by
  intro A V E
  let X : A.Zero 1 := A.omegaWireCoords31 z
  let x : V ⊗[k] Polynomial k := z.1.val m
  let x₀ := (Line.polyPiece31 k).lTensor V x
  let R : V →ₗ[k] V →ₗ[k] E := DR.Vectors.op o k W 1 1 m
  have hR : (polyPair (k:=k) (o:=o) W 0 0).raw m = R := by
    change Weight.χ k 0 • DR.Vectors.op o k W 1 1 m = _
    rw [show Weight.χ k 0 = (1:k) by simp [Weight.χ], one_smul]
  have hh : (A.horizontal X 0).val m = 0 :=
    (A.horizontalCut_at X m 0).symm.trans (Seed.horizontal_zero o (A.slice X m) 0)
  have hb : (A.term X 0 0).val m = HRForms.binary (A:=V) (B:=V) (C:=E) 1 0 0 0 R x₀ x₀ := by
    have e : (A.term X 0 0).val m =
        HRForms.binary (A:=V) (B:=V) (C:=E) 1 0 0 0 ((polyPair (k:=k) (o:=o) W 0 0).raw m) x₀ x₀ :=
      A.omegaOne_termEvenCut31 z m
    rw [hR] at e
    exact e
  let F := (Line.poly31 k).toLinearMap.lTensor E
  let c : E ⊗[k] Polynomial k := (2:k)⁻¹ •
    HigherReconstruction.OddRoof.CompletedInterval.bracket (k:=k) (V:=V) (U:=V) (W:=E) R x x
  have hC : (A.curv X 0).val m = F c := by
    rw [A.omegaOne_curvEvenCut_read31 X m, hh, zero_add, hb]
    change (2:k)⁻¹ • HRForms.binary (A:=V) (B:=V) (C:=E) 1 0 0 0 R
      ((Line.polyPiece31 k).lTensor V x) ((Line.polyPiece31 k).lTensor V x) = _
    rw [Line.cut_even_binary31]
    exact (map_smul F ((2:k)⁻¹) (HigherReconstruction.OddRoof.CompletedInterval.bracket R x x)).symm
  change (A.curv X 0).val m = 0 ↔ c = 0
  rw [hC]
  constructor
  · intro h
    apply Line.poly_tensor_injective31 k E
    rw [map_zero]
    exact h
  · intro h
    rw [h, map_zero]

#print axioms nativePolyOmegaOne_evenAt31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
