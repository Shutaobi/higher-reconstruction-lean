import HigherReconstruction.DiagonalOptionFrame
import HigherReconstruction.DiagonalResidueProbe

/-!
# Matrix rows of the closed-point differential

After applying S → S/I the first row is (1−s) times the second
row, and the second row vanishes. These equations are for every input,
not only closed homogeneous elements.
-/

namespace HigherReconstruction.DiagonalResidue
noncomputable section
open MvPowerSeries FormalDiagonalHessian CompletedDiagonalFormal CompletedDiagonalOperators
open DiagonalWeights DiagonalCurved DiagonalPowerBoxes DiagonalTower
open DiagonalRect DiagonalExterior DiagonalPhi DiagonalEnd ExteriorFiniteBasis
variable {k I : Type*} [Field k] [Fintype I] [CharZero k]
    (F : MvPowerSeries I (Periodic k))

abbrev lo (j : Leg I) := test (adapted F) (Sum.inl j)
abbrev hi (j : Leg I) := test (adapted F) (Sum.inr j)

theorem lo_apply (j : Leg I) (x : Big (S k I) I) :
    lo F j x = modI k I ((exteriorPiBasis (S k I) I).repr (together (S k I) I x).1 j) := by
  change modI k I ((pairedBasis (S k I) I).repr x (Sum.inl j)) = _
  rw [paired_left]

theorem hi_apply (j : Leg I) (x : Big (S k I) I) :
    hi F j x = modI k I ((exteriorPiBasis (S k I) I).repr (together (S k I) I x).2 j) := by
  change modI k I ((pairedBasis (S k I) I).repr x (Sum.inr j)) = _
  rw [paired_right]

omit [CharZero k] in
theorem residual_apply (x : Big (S k I) I) :
    (residual k I).val x = (1-ratio : Coeff k I) • contract (LinearMap.proj none) x := rfl

variable [DecidableEq I]

theorem test_d (h : Nonlinear F) (j : (adapted F).idx) (x : Big (S k I) I) :
    test (adapted F) j (DDelta F x) = test (adapted F) j ((residual k I).val x) := by
  apply sub_eq_zero.mp
  rw [← map_sub,test_apply,modI_zero]
  let T : slice k I 1 →ₗ[Coeff k I] S k I :=
    (((adapted F).b.coord j).restrictScalars (Coeff k I)).comp
      (((LinearMap.applyₗ x : Module.End (S k I) (Big (S k I) I) →ₗ[S k I] Big (S k I) I).restrictScalars
        (Coeff k I)).comp (slice k I 1).subtype)
  exact cut_map T _ _ (d_mod_ideal F h)

theorem lo_d (h : Nonlinear F) (j : Leg I) (x : Big (S k I) I) :
    lo F j (DDelta F x) = (1-ratio : Coeff k I) • hi F j x := by
  change test (adapted F) (Sum.inl j) (DDelta F x) = _
  rw [test_d F h,residual_apply,← IsScalarTower.algebraMap_smul (S k I) (1-ratio : Coeff k I),
    map_smul,IsScalarTower.algebraMap_smul]
  change (1-ratio : Coeff k I) • lo F j (contract (LinearMap.proj none) x) = _
  rw [lo_apply,hi_apply,contract_rows]

theorem hi_d (h : Nonlinear F) (j : Leg I) (x : Big (S k I) I) :
    hi F j (DDelta F x) = 0 := by
  change test (adapted F) (Sum.inr j) (DDelta F x) = _
  rw [test_d F h,residual_apply,← IsScalarTower.algebraMap_smul (S k I) (1-ratio : Coeff k I),
    map_smul,IsScalarTower.algebraMap_smul]
  change (1-ratio : Coeff k I) • hi F j (contract (LinearMap.proj none) x) = _
  rw [hi_apply,contract_rows]
  simp only [map_zero,Finsupp.zero_apply,smul_zero]

#print axioms lo_d
#print axioms hi_d
end
end HigherReconstruction.DiagonalResidue
