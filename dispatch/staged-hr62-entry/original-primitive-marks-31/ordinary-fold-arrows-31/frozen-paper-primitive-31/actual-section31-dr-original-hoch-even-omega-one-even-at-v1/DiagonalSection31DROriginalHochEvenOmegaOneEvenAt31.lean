import HigherReconstruction.DiagonalSection31DROriginalOmegaOneEvenReads31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneEvenCompare31
import HigherReconstruction.HRFormsActualOps

/-! The original target Ω₁ even curvature uses the genuine normalized
Hochschild d₁ and b₁₁ at the unchanged cut. This is distinct from the
one-form slope and from the Ω₀ scalar vertex curvature. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativeHochEvenOmegaOne_horizontalEvenAt31 (P : Palette k I) (W : ℕ)
    (z : DR.Hochschild.chain P .even (W:ℤ) 1 × DR.Hochschild.chain P .even (W:ℤ) 0)
    (m : ℕ) :
    let A := hochOps P W
    let V := Trunc P .even (W:ℤ) 1 m
    let E := Trunc P .even (W:ℤ) 2 m
    let D : V →ₗ[k] E := IntervalQuotient.d P .even (W:ℤ) 1 m
    (A.horizontal (A.omegaWireCoords31 z) 0).val m =
      D.rTensor (Forms k 1) ((Line.poly31 k).toLinearMap.lTensor V (z.1.val m)) := by
  intro A V E D
  let X : A.Zero 1 := A.omegaWireCoords31 z
  change (A.unary.horizontal 0 (Forms k 1) (A.read X 0)).val m = _
  rw [HRForms.Chain.horizontal_at]
  change D.rTensor (Forms k 1) ((A.read X 0).val m) = _
  have e : (A.read X 0).val m = (Line.poly31 k).toLinearMap.lTensor V (z.1.val m) :=
    A.omegaOne_readEvenCut31 z m
  rw [e]

theorem nativeHochEvenOmegaOne_binaryEvenAt31 (P : Palette k I) (W : ℕ)
    (z : DR.Hochschild.chain P .even (W:ℤ) 1 × DR.Hochschild.chain P .even (W:ℤ) 0)
    (m : ℕ) :
    let A := hochOps P W
    let V := Trunc P .even (W:ℤ) 1 m
    let E := Trunc P .even (W:ℤ) 2 m
    let R : V →ₗ[k] V →ₗ[k] E := IntervalQuotient.b P .even (W:ℤ) 1 1 m
    let x₀ := (Line.polyPiece31 k).lTensor V (z.1.val m)
    (A.term (A.omegaWireCoords31 z) 0 0).val m =
      HRForms.binary (A:=V) (B:=V) (C:=E) 1 0 0 0 R x₀ x₀ := by
  intro A V E R x₀
  have hR : (normalizedPair (P:=P) W 0 0).raw m = R := by
    change Weight.χ k 0 • IntervalQuotient.b P .even (W:ℤ) 1 1 m = _
    rw [show Weight.χ k 0 = (1:k) by simp [Weight.χ], one_smul]
  have e := A.omegaOne_termEvenCut31 z m
  dsimp only at e
  have hPair : A.pair 0 0 = normalizedPair (P:=P) W 0 0 := normalizedPair_eq P W 0 0
  rw [hPair, hR] at e
  exact e

theorem nativeHochEvenOmegaOne_evenAt31 (P : Palette k I) (W : ℕ)
    (z : DR.Hochschild.chain P .even (W:ℤ) 1 × DR.Hochschild.chain P .even (W:ℤ) 0)
    (m : ℕ) :
    let A := hochOps P W
    let V := Trunc P .even (W:ℤ) 1 m
    let E := Trunc P .even (W:ℤ) 2 m
    let D : V →ₗ[k] E := IntervalQuotient.d P .even (W:ℤ) 1 m
    let R : V →ₗ[k] V →ₗ[k] E := IntervalQuotient.b P .even (W:ℤ) 1 1 m
    let dRow : E ⊗[k] Polynomial k := D.rTensor (Polynomial k) (z.1.val m)
    let bRow : E ⊗[k] Polynomial k := HigherReconstruction.OddRoof.CompletedInterval.bracket
      (k:=k) (V:=V) (U:=V) (W:=E) R (z.1.val m) (z.1.val m)
    (A.curv (A.omegaWireCoords31 z) 0).val m = 0 ↔
      dRow + (2:k)⁻¹ • bRow = 0 := by
  intro A V E D R dRow bRow
  let X : A.Zero 1 := A.omegaWireCoords31 z
  exact Line.even_fromOriginalReads31 D R (z.1.val m) ((A.horizontal X 0).val m)
    ((A.term X 0 0).val m) ((A.curv X 0).val m)
    (A.omegaOne_curvEvenCut_read31 X m) (nativeHochEvenOmegaOne_horizontalEvenAt31 P W z m)
    (nativeHochEvenOmegaOne_binaryEvenAt31 P W z m)

#print axioms nativeHochEvenOmegaOne_horizontalEvenAt31
#print axioms nativeHochEvenOmegaOne_binaryEvenAt31
#print axioms nativeHochEvenOmegaOne_evenAt31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
