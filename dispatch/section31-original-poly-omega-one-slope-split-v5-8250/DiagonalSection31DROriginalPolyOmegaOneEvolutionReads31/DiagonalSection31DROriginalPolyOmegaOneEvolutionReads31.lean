import HigherReconstruction.DiagonalSection31DROriginalOmegaOneEvolutionAt31
import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneVerticalAt31
import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneMixedMaps31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOnePolyCoefficientSwap31
import HigherReconstruction.HRFormsSourceApply

/-! The actual two side reads used by Ω₁ source evolution. They remain
proofs on the same original installed curvature and its original
degree-zero and degree-one polynomial wires. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativePolyOmegaOne_mixedCutFixed31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ) :
    let A := polyOps k o W
    let X := A.omegaWireCoords31 z
    let V := Weight.Trunc k I W 1 m
    let U := Weight.Trunc k I W 0 m
    let R : V →ₗ[k] U →ₗ[k] V := DR.Vectors.op o k W 1 0 m
    let L : U →ₗ[k] V →ₗ[k] V := Weight.χ k (-1:ℤ) • DR.Vectors.op o k W 0 1 m
    let y₁ := (A.D 0).omegaSignedOddAt31 z.2 m
    let x₀ := (Line.polyPiece31 k).lTensor V (z.1.val m)
    (A.term X 1 0).val m = HRForms.binary (A:=V) (B:=U) (C:=V) 1 (-1) 0 1 R x₀ y₁ ∧
    (A.term X 1 1).val m = HRForms.binary (A:=U) (B:=V) (C:=V) 1 0 1 0 L y₁ x₀ := by
  intro A X V U R L y₁ x₀
  have hR : (polyPair (k:=k) (o:=o) W 0 (-1)).raw m = R :=
    nativePolyOmegaOne_mixedRMap31 o W m
  have hL : (polyPair (k:=k) (o:=o) W (-1) 0).raw m = L :=
    nativePolyOmegaOne_mixedLMap31 o W m
  have e := nativePolyOmegaOne_mixedAt31 (o:=o) z m
  dsimp only at e
  rw [hR, hL] at e
  exact e

omit [CharZero k] in
theorem nativePolyOmegaOne_shiftedSwap31 (o : Weight.Labels I) (W m : ℕ)
    (v : Weight.Trunc k I W 1 m) (u : Weight.Trunc k I W 0 m) :
    (Weight.χ k (-1:ℤ) • DR.Vectors.op o k W 0 1 m) u v =
      DR.Vectors.op o k W 1 0 m v u := by
  have e := omegaPolyCoefficientSwap31 o W m v u
  rw [nativePolyOmegaOne_mixedRMap31 o W m, nativePolyOmegaOne_mixedLMap31 o W m] at e
  exact e

theorem nativePolyOmegaOne_horizontalZeroAt31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ) :
    let A := polyOps k o W
    (A.horizontal (A.omegaWireCoords31 z) 1).val m = 0 := by
  intro A
  let X : A.Zero 1 := A.omegaWireCoords31 z
  exact (A.horizontalCut_at X m 1).symm.trans (Seed.horizontal_zero o (A.slice X m) 1)

#print axioms nativePolyOmegaOne_mixedCutFixed31
#print axioms nativePolyOmegaOne_shiftedSwap31
#print axioms nativePolyOmegaOne_horizontalZeroAt31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
