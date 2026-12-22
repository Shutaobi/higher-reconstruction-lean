import HigherReconstruction.DiagonalSection31DROriginalOmegaOneHochCoefficientSwap31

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


omit [CharZero k] in
theorem nativeHochEvenOmegaOne_muR31 (P : Palette k I) (W m : ℕ) :
    (normalizedPair (P:=P) W 0 (-1)).raw m = IntervalQuotient.b P .even (W:ℤ) 1 0 m := by
  change Weight.χ k 0 • IntervalQuotient.b P .even (W:ℤ) 1 0 m = _
  rw [show Weight.χ k 0 = (1:k) by simp [Weight.χ], one_smul]

omit [CharZero k] in
theorem nativeHochEvenOmegaOne_muL31 (P : Palette k I) (W m : ℕ) :
    (normalizedPair (P:=P) W (-1) 0).raw m =
      Weight.χ k (-1:ℤ) • IntervalQuotient.b P .even (W:ℤ) 0 1 m := by
  change Weight.χ k (-1:ℤ) • IntervalQuotient.b P .even (W:ℤ) 0 1 m = _
  rfl

omit [CharZero k] in
theorem nativeHochEvenOmegaOne_shiftedSwap31 (P : Palette k I) (W m : ℕ)
    (v : Trunc P .even (W:ℤ) 1 m) (u : Trunc P .even (W:ℤ) 0 m) :
    (Weight.χ k (-1:ℤ) • IntervalQuotient.b P .even (W:ℤ) 0 1 m) u v =
      IntervalQuotient.b P .even (W:ℤ) 1 0 m v u := by
  have e := omegaHochCoefficientSwap31 P W m v u
  rw [nativeHochEvenOmegaOne_muR31 P W m, nativeHochEvenOmegaOne_muL31 P W m] at e
  exact e

#print axioms nativeHochEvenOmegaOne_muR31
#print axioms nativeHochEvenOmegaOne_muL31
#print axioms nativeHochEvenOmegaOne_shiftedSwap31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
