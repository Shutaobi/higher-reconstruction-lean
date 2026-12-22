import HigherReconstruction.DiagonalSection31DROriginalOmegaOneEvolutionAt31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneHochCoefficientSwap31
import HigherReconstruction.DiagonalSection31DROriginalHochEvenOmegaOneEvolutionReads31

/-! The target Ω₁ degree-one row: the actual even Hochschild quotient
differential from degree 0 to degree 1 remains, together with both
original signed binary terms on the same normalized quotient. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativeHochEvenOmegaOne_evolutionAt31 (P : Palette k I) (W : ℕ)
    (z : DR.Hochschild.chain P .even (W:ℤ) 1 × DR.Hochschild.chain P .even (W:ℤ) 0)
    (m : ℕ) :
    let A := hochOps P W
    let V := Trunc P .even (W:ℤ) 1 m
    let U := Trunc P .even (W:ℤ) 0 m
    let D₀ : U →ₗ[k] V := IntervalQuotient.d P .even (W:ℤ) 0 m
    let R₀ : V →ₗ[k] U →ₗ[k] V := IntervalQuotient.b P .even (W:ℤ) 1 0 m
    let dRow : V ⊗[k] Polynomial k := D₀.rTensor (Polynomial k) (z.2.val m)
    let bRow : V ⊗[k] Polynomial k :=
      HigherReconstruction.OddRoof.CompletedInterval.bracket (k:=k)
        (V:=V) (U:=U) (W:=V) R₀ (z.1.val m) (z.2.val m)
    (A.curv (A.omegaWireCoords31 z) 1).val m = 0 ↔
      Polynomial.derivative.lTensor V (z.1.val m) = dRow + bRow := by
  intro A V U D₀ R₀ dRow bRow
  let X : A.Zero 1 := A.omegaWireCoords31 z
  let L : U →ₗ[k] V →ₗ[k] V := Weight.χ k (-1:ℤ) • IntervalQuotient.b P .even (W:ℤ) 0 1 m
  let y₁ := (A.D 0).omegaSignedOddAt31 z.2 m
  let H : V ⊗[k] Forms k 1 := (A.horizontal X 1).val m
  have hH : H = D₀.rTensor (Forms k 1) ((piece k 1 1).subtype.lTensor U y₁) :=
    nativeHochEvenOmegaOne_horizontalAt31 P W z m
  exact Line.evolution_fromOriginalReads31 D₀ R₀ L (nativeHochEvenOmegaOne_shiftedSwap31 P W m) (z.1.val m) (z.2.val m)
    y₁ H ((A.vertical X 1).val m) ((A.term X 1 0).val m) ((A.term X 1 1).val m)
    ((A.curv X 1).val m) (A.omegaOne_curvCut_read31 X m) hH
    (A.omegaWireCoords_verticalAt31 z m) (nativeHochEvenOmegaOne_mixedRightAt31 P W z m)
    (nativeHochEvenOmegaOne_mixedLeftAt31 P W z m)
    ((A.D 0).omegaSignedOddAt_eq_neg31 z.2 m)

#print axioms nativeHochEvenOmegaOne_evolutionAt31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
