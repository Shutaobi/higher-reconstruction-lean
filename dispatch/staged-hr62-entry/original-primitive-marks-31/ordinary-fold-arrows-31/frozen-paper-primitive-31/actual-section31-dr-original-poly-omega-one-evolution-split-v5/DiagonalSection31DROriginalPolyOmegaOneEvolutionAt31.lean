import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneEvolutionReads31

/-! The source degree-one Ω₁ curvature is the original polynomial
evolution equation, by its independently proved finite reads. -/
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
  let R : V →ₗ[k] U →ₗ[k] V := DR.Vectors.op o k W 1 0 m
  let L : U →ₗ[k] V →ₗ[k] V := Weight.χ k (-1:ℤ) • DR.Vectors.op o k W 0 1 m
  let D : U →ₗ[k] V := 0
  let y₁ := (A.D 0).omegaSignedOddAt31 z.2 m
  let H : V ⊗[k] Forms k 1 := (A.horizontal X 1).val m
  have hh : H = D.rTensor (Forms k 1) ((piece k 1 1).subtype.lTensor U y₁) := by
    have hH : H = 0 := nativePolyOmegaOne_horizontalZeroAt31 o W z m
    have hD : D = 0 := rfl
    rw [hH, hD, LinearMap.rTensor_zero, LinearMap.zero_apply]
  have hB := nativePolyOmegaOne_mixedCutFixed31 o W z m
  have h := Line.evolution_fromOriginalReads31 D R L (nativePolyOmegaOne_shiftedSwap31 o W m)
    (z.1.val m) (z.2.val m) y₁ H ((A.vertical X 1).val m)
    ((A.term X 1 0).val m) ((A.term X 1 1).val m) ((A.curv X 1).val m)
    (A.omegaOne_curvCut_read31 X m) hh (nativePolyOmegaOne_verticalAt31 (o:=o) z m)
    hB.1 hB.2 ((A.D 0).omegaSignedOddAt_eq_neg31 z.2 m)
  have hD : D = 0 := rfl
  rw [hD, LinearMap.rTensor_zero, LinearMap.zero_apply, zero_add] at h
  exact h

#print axioms nativePolyOmegaOne_evolutionAt31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
