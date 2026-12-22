import HigherReconstruction.HRFormsPointZero
import HigherReconstruction.HRFormsActualOps

/-! At form dimension zero on the original polyvector tower, read the
   actual remaining curvature term in the same scalar units as
   DR.Vectors.law. This uses the unchanged Ω₀ simplex and its original
   scalar coordinate, not a replacement MC locus. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct

variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]

theorem nativePolyPoint_termAt31 (o : Weight.Labels I) (W : ℕ)
    (x : Weight.Pos k I W 1) (m : ℕ) :
    ((polyOps k o W).term ((polyOps k o W).pointEquiv.symm (srcUnit x)) 0 0).val m =
      Weight.Shell.b o (Weight.window k I W 1 m x) (Weight.window k I W 1 m x)
        ⊗ₜ[k] (1 : Forms k 0) := by
  let A := polyOps k o W
  let X := A.pointEquiv.symm (srcUnit x)
  let v := Weight.window k I W 1 m x
  have hx : (X 0).val m = v ⊗ₜ[k] unitForm k 0 := rfl
  have hχ : Weight.χ k (0 : ℤ) = 1 := by simp [Weight.χ]
  have hb : (A.pair 0 0).raw m v v = Weight.Shell.b o v v := by
    change ((Weight.χ k (0 : ℤ) • DR.Vectors.op o k W 1 1 m) v) v =
      Weight.Shell.b o v v
    simp only [LinearMap.smul_apply, hχ, one_smul, DR.Vectors.op_at]
  change HRForms.binary 0 0 0 0 ((A.pair 0 0).raw m) ((X 0).val m) ((X 0).val m) = _
  rw [hx, HRForms.binary_pure]
  change Weight.χ k (0 : ℤ) • (((A.pair 0 0).raw m v v) ⊗ₜ[k]
    ((1 : Forms k 0) * 1)) = _
  rw [hχ, one_smul, one_mul, hb]

theorem nativePolyPoint_horizontalZero31 (o : Weight.Labels I) (W : ℕ)
    (x : (polyOps k o W).Zero 0) : (polyOps k o W).horizontal x 0 = 0 := by
  let A := polyOps k o W
  apply Subtype.ext
  funext m
  change (A.unary.horizontal 0 (Forms k 0) (A.read x 0)).val m = 0
  rw [HRForms.Chain.horizontal_at]
  change (0 : Weight.Trunc k I W 1 m →ₗ[k] Weight.Trunc k I W 2 m).rTensor (Forms k 0)
    ((A.read x 0).val m) = 0
  rw [LinearMap.rTensor_zero, LinearMap.zero_apply]

#print axioms nativePolyPoint_termAt31
#print axioms nativePolyPoint_horizontalZero31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
