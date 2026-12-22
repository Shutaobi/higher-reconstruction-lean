import HigherReconstruction.DiagonalSection31DROriginalOmegaOneEvenReads31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneEvenCompare31
import HigherReconstruction.HRFormsSourceApply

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
  have e := A.omegaOne_termEvenCut31 z m
  dsimp only at e
  rw [polyPair_eq, hR] at e
  exact e

theorem nativePolyOmegaOne_evenAt31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ) :
    let A := polyOps k o W
    let V := Weight.Trunc k I W 1 m
    let E := Weight.Trunc k I W 2 m
    (A.curv (A.omegaWireCoords31 z) 0).val m = 0 ↔
      (2:k)⁻¹ • (HigherReconstruction.OddRoof.CompletedInterval.bracket (k:=k)
        (V:=V) (U:=V) (W:=E) (DR.Vectors.op o k W 1 1 m)
        (z.1.val m) (z.1.val m) : E ⊗[k] Polynomial k) = 0 := by
  intro A V E
  let X : A.Zero 1 := A.omegaWireCoords31 z
  let R : V →ₗ[k] V →ₗ[k] E := DR.Vectors.op o k W 1 1 m
  let D : V →ₗ[k] E := 0
  let x : V ⊗[k] Polynomial k := z.1.val m
  let H : E ⊗[k] Forms k 1 := (A.horizontal X 0).val m
  have hh : H = D.rTensor (Forms k 1) ((Line.poly31 k).toLinearMap.lTensor V x) := by
    have hH : H = 0 :=
      (A.horizontalCut_at X m 0).symm.trans (Seed.horizontal_zero o (A.slice X m) 0)
    have hD : D = 0 := rfl
    rw [hH, hD, LinearMap.rTensor_zero, LinearMap.zero_apply]
  have h := Line.even_fromOriginalReads31 D R x H
    ((A.term X 0 0).val m) ((A.curv X 0).val m)
    (A.omegaOne_curvEvenCut_read31 X m) hh (nativePolyOmegaOne_evenBinaryAt31 o W z m)
  have hD : D = 0 := rfl
  rw [hD, LinearMap.rTensor_zero, LinearMap.zero_apply, zero_add] at h
  exact h

#print axioms nativePolyOmegaOne_evenBinaryAt31
#print axioms nativePolyOmegaOne_evenAt31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
