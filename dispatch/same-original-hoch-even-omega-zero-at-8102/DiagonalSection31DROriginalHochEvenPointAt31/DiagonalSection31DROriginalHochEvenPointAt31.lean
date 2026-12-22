import HigherReconstruction.HRFormsPointZero
import HigherReconstruction.HRFormsActualOps

/-! The actual even-branch Ω₀ curvature on the original Hochschild
tower. The differential is the original quotient differential, not
the zero differential of the polyvector source. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct

variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativeHochEvenPoint_termAt31 (P : Palette k I) (W : ℕ)
    (x : Pos P .even (W:ℤ) 1) (m : ℕ) :
    ((hochOps P W).term ((hochOps P W).pointEquiv.symm (tgtUnit x)) 0 0).val m =
      IntervalQuotient.b P .even (W:ℤ) 1 1 m
        (IntervalQuotient.cut P .even (W:ℤ) 1 m x) (IntervalQuotient.cut P .even (W:ℤ) 1 m x)
        ⊗ₜ[k] (1 : Forms k 0) := by
  let A := hochOps P W
  let X := A.pointEquiv.symm (tgtUnit x)
  let v := IntervalQuotient.cut P .even (W:ℤ) 1 m x
  have hx : (X 0).val m = v ⊗ₜ[k] unitForm k 0 := rfl
  have hχ : Weight.χ k (0 : ℤ) = 1 := by simp [Weight.χ]
  have hb : (A.pair 0 0).raw m v v = IntervalQuotient.b P .even (W:ℤ) 1 1 m v v := by
    change ((Weight.χ k (0 : ℤ) • IntervalQuotient.b P .even (W:ℤ) 1 1 m) v) v = _
    simp only [hχ, one_smul]
  change HRForms.binary 0 0 0 0 ((A.pair 0 0).raw m) ((X 0).val m) ((X 0).val m) = _
  rw [hx, HRForms.binary_pure]
  change Weight.χ k (0 : ℤ) • (((A.pair 0 0).raw m v v) ⊗ₜ[k]
    ((1 : Forms k 0) * 1)) = _
  rw [hχ, one_smul, one_mul, hb]

theorem nativeHochEvenPoint_horizontalAt31 (P : Palette k I) (W : ℕ)
    (x : Pos P .even (W:ℤ) 1) (m : ℕ) :
    ((hochOps P W).horizontal ((hochOps P W).pointEquiv.symm (tgtUnit x)) 0).val m =
      IntervalQuotient.d P .even (W:ℤ) 1 m (IntervalQuotient.cut P .even (W:ℤ) 1 m x)
        ⊗ₜ[k] (1 : Forms k 0) := by
  let A := hochOps P W
  let X := A.pointEquiv.symm (tgtUnit x)
  let v := IntervalQuotient.cut P .even (W:ℤ) 1 m x
  have hx : (X 0).val m = v ⊗ₜ[k] unitForm k 0 := rfl
  have hread : (A.read X 0).val m = v ⊗ₜ[k] (1 : Forms k 0) := by
    change ((piece k 0 0).subtype.lTensor (Trunc P .even (W:ℤ) 1 m)) ((X 0).val m) = _
    rw [hx, LinearMap.lTensor_tmul]
    rfl
  change (A.unary.horizontal 0 (Forms k 0) (A.read X 0)).val m = _
  rw [HRForms.Chain.horizontal_at]
  change (IntervalQuotient.d P .even (W:ℤ) 1 m).rTensor (Forms k 0)
    ((A.read X 0).val m) = _
  rw [hread, LinearMap.rTensor_tmul]

#print axioms nativeHochEvenPoint_termAt31
#print axioms nativeHochEvenPoint_horizontalAt31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
