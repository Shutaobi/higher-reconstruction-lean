import HigherReconstruction.DiagonalSection31DROriginalOmegaOneMixedAt31
import HigherReconstruction.HRFormsActualOps

/-! The actual even Hochschild horizontal differential reads the
original degree-zero quotient d on the same negative dt₀ wire. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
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

#print axioms nativeHochEvenOmegaOne_horizontalAt31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
