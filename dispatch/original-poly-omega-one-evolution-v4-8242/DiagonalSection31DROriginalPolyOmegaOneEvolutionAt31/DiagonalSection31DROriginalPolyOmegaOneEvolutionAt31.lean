import HigherReconstruction.DiagonalSection31DROriginalOmegaOneEvolutionAt31
import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneVerticalAt31
import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneMixedMaps31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOnePolyCoefficientSwap31
import HigherReconstruction.HRFormsSourceApply

/-! At the original finite source quotient, the genuine Ω₁ degree-one
curvature is equivalent to the original polynomial evolution equation.
The only use of D=0 is for the installed polyOps source. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativePolyOmegaOne_evolutionAt31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ) :
    let A := polyOps k o W
    let V := Weight.Trunc k I W 1 m
    let U := Weight.Trunc k I W 0 m
    (A.curv (A.omegaWireCoords31 z) 1).val m = 0 ↔
      Polynomial.derivative.lTensor V (z.1.val m) =
        (HigherReconstruction.OddRoof.CompletedInterval.bracket (k:=k) (V:=V) (U:=U) (W:=V)
          (DR.Vectors.op o k W 1 0 m : V →ₗ[k] U →ₗ[k] V)
          (z.1.val m) (z.2.val m) : V ⊗[k] Polynomial k) := by
  intro A V U
  let X : A.Zero 1 := A.omegaWireCoords31 z
  let D : U →ₗ[k] V := 0
  let R : V →ₗ[k] U →ₗ[k] V := DR.Vectors.op o k W 1 0 m
  let L : U →ₗ[k] V →ₗ[k] V := Weight.χ k (-1:ℤ) • DR.Vectors.op o k W 0 1 m
  let y₁ := (A.D 0).omegaSignedOddAt31 z.2 m
  let x₀ := (Line.polyPiece31 k).lTensor V (z.1.val m)
  let H : V ⊗[k] Forms k 1 := (A.horizontal X 1).val m
  have hHz : H = 0 :=
    (A.horizontalCut_at X m 1).symm.trans (Seed.horizontal_zero o (A.slice X m) 1)
  have hH : H = D.rTensor (Forms k 1) ((piece k 1 1).subtype.lTensor U y₁) := by
    have hD : D = 0 := rfl
    rw [hHz, hD, LinearMap.rTensor_zero, LinearMap.zero_apply]
  have hR : (polyPair (k:=k) (o:=o) W 0 (-1)).raw m = R :=
    nativePolyOmegaOne_mixedRMap31 o W m
  have hL : (polyPair (k:=k) (o:=o) W (-1) 0).raw m = L :=
    nativePolyOmegaOne_mixedLMap31 o W m
  have hB : (A.term X 1 0).val m =
        HRForms.binary (A:=V) (B:=U) (C:=V) 1 (-1) 0 1 R x₀ y₁ ∧
      (A.term X 1 1).val m =
        HRForms.binary (A:=U) (B:=V) (C:=V) 1 0 1 0 L y₁ x₀ := by
    have e := nativePolyOmegaOne_mixedAt31 (o:=o) z m
    dsimp only at e
    rw [hR, hL] at e
    exact e
  have hS (v : V) (u : U) : L u v = R v u := by
    have e := omegaPolyCoefficientSwap31 o W m v u
    rw [hR, hL] at e
    exact e
  have e := Line.evolution_fromOriginalReads31 D R L hS (z.1.val m) (z.2.val m)
    y₁ H ((A.vertical X 1).val m) ((A.term X 1 0).val m) ((A.term X 1 1).val m)
    ((A.curv X 1).val m) (A.omegaOne_curvCut_read31 X m) hH
    (nativePolyOmegaOne_verticalAt31 (o:=o) z m) hB.1 hB.2
    ((A.D 0).omegaSignedOddAt_eq_neg31 z.2 m)
  change (A.curv X 1).val m = 0 ↔ _
  have hD : D = 0 := rfl
  rw [hD, LinearMap.rTensor_zero, LinearMap.zero_apply, zero_add] at e
  exact e

#print axioms nativePolyOmegaOne_evolutionAt31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
