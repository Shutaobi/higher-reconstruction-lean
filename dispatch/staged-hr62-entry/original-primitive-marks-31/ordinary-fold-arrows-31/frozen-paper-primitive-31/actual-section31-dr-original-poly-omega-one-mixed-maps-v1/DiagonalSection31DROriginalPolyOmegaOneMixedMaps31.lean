import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneMixedAt31

/-! The coefficient maps of the two already verified original source
Ω₁ mixed terms, in an explicitly typed fixed-grade presentation.
Only reduction of the closed integer degree and χ is at issue. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]

theorem nativePolyOmegaOne_mixedRMap31 (o : Weight.Labels I) (W m : ℕ) :
    (polyPair (k:=k) (o:=o) W 0 (-1)).raw m = DR.Vectors.op o k W 1 0 m := by
  change Weight.χ k (0:ℤ) • DR.Vectors.op o k W 1 0 m = _
  rw [show Weight.χ k 0 = (1:k) by simp [Weight.χ], one_smul]

theorem nativePolyOmegaOne_mixedLMap31 (o : Weight.Labels I) (W m : ℕ) :
    (polyPair (k:=k) (o:=o) W (-1) 0).raw m =
      Weight.χ k (-1:ℤ) • DR.Vectors.op o k W 0 1 m := by
  change Weight.χ k (-1:ℤ) • DR.Vectors.op o k W 0 1 m = _
  rfl

#print axioms nativePolyOmegaOne_mixedRMap31
#print axioms nativePolyOmegaOne_mixedLMap31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
