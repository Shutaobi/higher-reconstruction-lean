import HigherReconstruction.DiagonalSection31DROriginalOmegaOneEvenReads31
import HigherReconstruction.HRFormsActualOps

/-! Same source and same original Schouten half-bracket, at exterior
degree zero of the installed one-simplex. The finite cut does not
restrict the degree of its interval polynomial. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativePolyOmegaOne_evenBinaryAt31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ) :
    let A := polyOps k o W
    let V := Weight.Trunc k I W 1 m
    let E := Weight.Trunc k I W 2 m
    let R : V →ₗ[k] V →ₗ[k] E := DR.Vectors.op o k W 1 1 m
    let x₀ := (Line.polyPiece31 k).lTensor V (z.1.val m)
    (A.term (A.omegaWireCoords31 z) 0 0).val m =
      HRForms.binary (A:=V) (B:=V) (C:=E) 1 0 0 0 R x₀ x₀ := by
  intro A V E R x₀
  have hR : (polyPair (k:=k) (o:=o) W 0 0).raw m = R := by
    change Weight.χ k 0 • DR.Vectors.op o k W 1 1 m = _
    rw [show Weight.χ k 0 = (1:k) by simp [Weight.χ], one_smul]
  have e : (A.term (A.omegaWireCoords31 z) 0 0).val m =
      HRForms.binary (A:=V) (B:=V) (C:=E) 1 0 0 0
        ((polyPair (k:=k) (o:=o) W 0 0).raw m) x₀ x₀ :=
    A.omegaOne_termEvenCut31 z m
  exact e.trans (congrArg
    (fun F : V →ₗ[k] V →ₗ[k] E => HRForms.binary (A:=V) (B:=V) (C:=E) 1 0 0 0 F x₀ x₀) hR)

#print axioms nativePolyOmegaOne_evenBinaryAt31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
