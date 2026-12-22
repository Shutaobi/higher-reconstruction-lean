import HigherReconstruction.DiagonalSection31DROriginalOmegaOneEvolutionAt31
import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneVerticalAt31
import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneMixedAt31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOnePolyCoefficientSwap31
import HigherReconstruction.HRFormsSourceApply

/-! At the original finite source quotient, the genuine Ω₁ degree-one
curvature is equivalent to the original polynomial evolution equation.
The only use of D=0 is for the installed polyOps source. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.CompletedInterval (bracket)
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativePolyOmegaOne_evolutionAt31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ) :
    let A := polyOps k o W
    (A.curv (A.omegaWireCoords31 z) 1).val m = 0 ↔
      Polynomial.derivative.lTensor (Weight.Trunc k I W 1 m) (z.1.val m) =
        bracket (DR.Vectors.op o k W 1 0 m) (z.1.val m) (z.2.val m) := by
  intro A
  let X : A.Zero 1 := A.omegaWireCoords31 z
  let V := Weight.Trunc k I W 1 m
  let U := Weight.Trunc k I W 0 m
  let D : U →ₗ[k] V := 0
  let R : V →ₗ[k] U →ₗ[k] V := (polyPair (k:=k) (o:=o) W 0 (-1)).raw m
  let L : U →ₗ[k] V →ₗ[k] V := (polyPair (k:=k) (o:=o) W (-1) 0).raw m
  let y₁ := (A.D 0).omegaSignedOddAt31 z.2 m
  let x₀ := (Line.polyPiece31 k).lTensor V (z.1.val m)
  let H : V ⊗[k] Forms k 1 := (A.horizontal X 1).val m
  have hHz : H = 0 :=
    (A.horizontalCut_at X m 1).symm.trans (Seed.horizontal_zero o (A.slice X m) 1)
  have hH : H = D.rTensor (Forms k 1) ((piece k 1 1).subtype.lTensor U y₁) := by
    have hD : D = 0 := rfl
    rw [hHz, hD, LinearMap.rTensor_zero, LinearMap.zero_apply]
  have hR : R = DR.Vectors.op o k W 1 0 m := by
    change Weight.χ k 0 • DR.Vectors.op o k W 1 0 m = _
    rw [show Weight.χ k 0 = (1:k) by simp [Weight.χ], one_smul]
  have hB : (A.term X 1 0).val m = HRForms.binary 1 (-1) 0 1 R x₀ y₁ ∧
      (A.term X 1 1).val m = HRForms.binary 1 0 1 0 L y₁ x₀ :=
    nativePolyOmegaOne_mixedAt31 (o:=o) z m
  have hS (v : V) (u : U) : L u v = R v u := omegaPolyCoefficientSwap31 o W m v u
  have e := Line.evolution_fromOriginalReads31 D R L hS (z.1.val m) (z.2.val m)
    y₁ H ((A.vertical X 1).val m) ((A.term X 1 0).val m) ((A.term X 1 1).val m)
    ((A.curv X 1).val m) (A.omegaOne_curvCut_read31 X m) hH
    (nativePolyOmegaOne_verticalAt31 (o:=o) z m) hB.1 hB.2
    ((A.D 0).omegaSignedOddAt_eq_neg31 z.2 m)
  change (A.curv X 1).val m = 0 ↔ _
  have hD : D = 0 := rfl
  rw [hD, LinearMap.rTensor_zero, LinearMap.zero_apply, zero_add, hR] at e
  exact e

#print axioms nativePolyOmegaOne_evolutionAt31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
