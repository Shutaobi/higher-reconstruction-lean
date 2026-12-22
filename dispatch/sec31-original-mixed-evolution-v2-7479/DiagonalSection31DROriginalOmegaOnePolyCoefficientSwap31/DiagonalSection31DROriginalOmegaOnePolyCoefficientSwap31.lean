import HigherReconstruction.HRFormsFinitePair

/-! At the same original polynomial window, shifted (−1,0) and (0,−1)
coefficient brackets agree after swapping arguments. The quotient window,
including its label and induced Schouten operation, is not changed. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.OddRoof.DiscChart
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]

theorem omegaPolyCoefficientSwap31 (o : Weight.Labels I) (W m : ℕ)
    (x : Weight.Trunc k I W 1 m) (y : Weight.Trunc k I W 0 m) :
    (polyPair (k:=k) (o:=o) W (-1) 0).raw m y x =
      (polyPair (k:=k) (o:=o) W 0 (-1)).raw m x y := by
  change ((Weight.χ k (-1) • DR.Vectors.op o k W 0 1 m) y) x =
    ((Weight.χ k 0 • DR.Vectors.op o k W 1 0 m) x) y
  simp only [LinearMap.smul_apply, show Weight.χ k (-1) = (-1:k) by simp [Weight.χ],
    show Weight.χ k 0 = (1:k) by simp [Weight.χ], neg_one_smul, one_smul, DR.Vectors.op_at]
  obtain ⟨u, rfl⟩ := Weight.window_onto (k:=k) (I:=I) (W:=W) (d:=1) (m:=m) x
  obtain ⟨v, rfl⟩ := Weight.window_onto (k:=k) (I:=I) (W:=W) (d:=0) (m:=m) y
  rw [Weight.Shell.cut_b v u m, Weight.Shell.cut_b u v m]
  have h : Weight.Shell.B o k W 0 1 v u = -(Weight.Shell.B o k W 1 0 u v) := by
    apply Subtype.ext
    simpa only [Weight.Shell.B_val, Submodule.coe_neg,
      show Weight.eps k 0 1 = (1:k) by simp [Weight.eps], one_smul] using
      (Weight.skew o 0 1 v.val u.val)
  rw [h, map_neg, neg_neg]

#print axioms omegaPolyCoefficientSwap31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
