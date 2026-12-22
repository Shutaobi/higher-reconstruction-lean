import HigherReconstruction.DiagonalSection31DROriginalOmegaOneEvolutionAt31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneHochCoefficientSwap31
import HigherReconstruction.HRFormsActualOps

/-! The target Ω₁ degree-one row: the actual even Hochschild quotient
differential from degree 0 to degree 1 remains, together with both
original signed binary terms on the same normalized quotient. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.CompletedInterval (bracket)
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativeHochEvenOmegaOne_horizontalAt31 (P : Palette k I) (W : ℕ)
    (z : DR.Hochschild.chain P .even (W:ℤ) 1 × DR.Hochschild.chain P .even (W:ℤ) 0)
    (m : ℕ) :
    let A := hochOps P W
    let y₁ := (A.D 0).omegaSignedOddAt31 z.2 m
    (A.horizontal (A.omegaWireCoords31 z) 1).val m =
      (IntervalQuotient.d P .even (W:ℤ) 0 m).rTensor (Forms k 1)
        ((piece k 1 1).subtype.lTensor (Trunc P .even (W:ℤ) 0 m) y₁) := by
  intro A y₁
  let X : A.Zero 1 := A.omegaWireCoords31 z
  let U := Trunc P .even (W:ℤ) 0 m
  let D₀ := IntervalQuotient.d P .even (W:ℤ) 0 m
  have hy : (X 1).val m = y₁ := A.omegaWireCoords_signedOddAt31 z m
  have hread : (A.read X 1).val m = (piece k 1 1).subtype.lTensor U y₁ := by
    change (piece k 1 1).subtype.lTensor U ((X 1).val m) = _
    rw [hy]
  change (A.unary.horizontal (-(1:ℤ)) (Forms k 1) (A.read X 1)).val m = _
  rw [HRForms.Chain.horizontal_at]
  change D₀.rTensor (Forms k 1) ((A.read X 1).val m) = _
  rw [hread]

theorem nativeHochEvenOmegaOne_evolutionAt31 (P : Palette k I) (W : ℕ)
    (z : DR.Hochschild.chain P .even (W:ℤ) 1 × DR.Hochschild.chain P .even (W:ℤ) 0)
    (m : ℕ) :
    let A := hochOps P W
    (A.curv (A.omegaWireCoords31 z) 1).val m = 0 ↔
      Polynomial.derivative.lTensor (Trunc P .even (W:ℤ) 1 m) (z.1.val m) =
        (IntervalQuotient.d P .even (W:ℤ) 0 m).rTensor (Polynomial k) (z.2.val m) +
          bracket (IntervalQuotient.b P .even (W:ℤ) 1 0 m) (z.1.val m) (z.2.val m) := by
  intro A
  let X : A.Zero 1 := A.omegaWireCoords31 z
  let V := Trunc P .even (W:ℤ) 1 m
  let U := Trunc P .even (W:ℤ) 0 m
  let D : U →ₗ[k] V := IntervalQuotient.d P .even (W:ℤ) 0 m
  let R : V →ₗ[k] U →ₗ[k] V := (normalizedPair (P:=P) W 0 (-1)).raw m
  let L : U →ₗ[k] V →ₗ[k] V := (normalizedPair (P:=P) W (-1) 0).raw m
  let y₁ := (A.D 0).omegaSignedOddAt31 z.2 m
  let x₀ := (Line.polyPiece31 k).lTensor V (z.1.val m)
  let H : V ⊗[k] Forms k 1 := (A.horizontal X 1).val m
  have hH : H = D.rTensor (Forms k 1) ((piece k 1 1).subtype.lTensor U y₁) :=
    nativeHochEvenOmegaOne_horizontalAt31 P W z m
  have hR : R = IntervalQuotient.b P .even (W:ℤ) 1 0 m := by
    change Weight.χ k 0 • IntervalQuotient.b P .even (W:ℤ) 1 0 m = _
    rw [show Weight.χ k 0 = (1:k) by simp [Weight.χ], one_smul]
  have hB : (A.term X 1 0).val m = HRForms.binary 1 (-1) 0 1 R x₀ y₁ ∧
      (A.term X 1 1).val m = HRForms.binary 1 0 1 0 L y₁ x₀ :=
    A.omegaWireCoords_mixedAt31 z m
  have hS (v : V) (u : U) : L u v = R v u := omegaHochCoefficientSwap31 P W m v u
  have e := Line.evolution_fromOriginalReads31 D R L hS (z.1.val m) (z.2.val m)
    y₁ H ((A.vertical X 1).val m) ((A.term X 1 0).val m) ((A.term X 1 1).val m)
    ((A.curv X 1).val m) (A.omegaOne_curvCut_read31 X m) hH
    (A.omegaWireCoords_verticalAt31 z m) hB.1 hB.2
    ((A.D 0).omegaSignedOddAt_eq_neg31 z.2 m)
  change (A.curv X 1).val m = 0 ↔ _
  rw [hR] at e
  exact e

#print axioms nativeHochEvenOmegaOne_horizontalAt31
#print axioms nativeHochEvenOmegaOne_evolutionAt31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
