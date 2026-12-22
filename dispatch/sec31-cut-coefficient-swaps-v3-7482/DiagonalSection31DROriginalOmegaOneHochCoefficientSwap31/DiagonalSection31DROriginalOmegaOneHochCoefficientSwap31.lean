import HigherReconstruction.HRFormsFinitePair

/-! At the same original even Hochschild cut, the two mixed coefficient
brackets agree after swapping arguments in the shifted grading. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.BarCoderivation (koszulSign)
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]

theorem omegaHochCoefficientSwap31 (P : Palette k I) (W m : ℕ)
    (x : Trunc P .even (W:ℤ) 1 m) (y : Trunc P .even (W:ℤ) 0 m) :
    (normalizedPair (P:=P) W (-1) 0).raw m y x =
      (normalizedPair (P:=P) W 0 (-1)).raw m x y := by
  change ((Weight.χ k (-1) • IntervalQuotient.b P .even (W:ℤ) 0 1 m) y) x =
    ((Weight.χ k 0 • IntervalQuotient.b P .even (W:ℤ) 1 0 m) x) y
  simp only [LinearMap.smul_apply, show Weight.χ k (-1) = (-1:k) by simp [Weight.χ],
    show Weight.χ k 0 = (1:k) by simp [Weight.χ], neg_one_smul, one_smul]
  obtain ⟨u, rfl⟩ := (layer P .even (W:ℤ) 1 m).mkQ_surjective x
  obtain ⟨v, rfl⟩ := (layer P .even (W:ℤ) 0 m).mkQ_surjective y
  change -(IntervalQuotient.b P .even (W:ℤ) 0 1 m
      (IntervalQuotient.cut P .even (W:ℤ) 0 m v)
      (IntervalQuotient.cut P .even (W:ℤ) 1 m u)) =
    IntervalQuotient.b P .even (W:ℤ) 1 0 m
      (IntervalQuotient.cut P .even (W:ℤ) 1 m u)
      (IntervalQuotient.cut P .even (W:ℤ) 0 m v)
  rw [IntervalQuotient.cut_b, IntervalQuotient.cut_b]
  have h : IntervalQuotient.B P .even (W:ℤ) 0 1 v u =
      -(IntervalQuotient.B P .even (W:ℤ) 1 0 u v) := by
    apply Subtype.ext
    simpa only [IntervalQuotient.B_val, Submodule.coe_neg, br,
      show koszulSign k (0*1) = (1:k) by simp [koszulSign], one_smul] using
      (HigherReconstruction.OddRoof.Taylor.skew (HigherReconstruction.Characteristic.Unfold.wt (Side.even).parity P.g) 0 1 v.val u.val)
  rw [h, map_neg, neg_neg]
  rfl

#print axioms omegaHochCoefficientSwap31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
