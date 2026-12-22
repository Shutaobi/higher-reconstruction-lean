import HigherReconstruction.DiagonalBRTVNativeScalarBoundaryOnCycles21
import HigherReconstruction.DiagonalBRTVComplete

/-! The literal coordinate-power identity homotopies kill the actual
native End cohomology at the common total-degree jet. The intermediate
coordinate box is only a bound on the annihilator, not a jet model. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian DiagonalRight DiagonalCurved
open Characteristic.Upper (H Ar idP)
open scoped Pointwise
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
  {p : Periodic (P k I)}

theorem nativeScalarCoordinateBoundaries_totalJet21 (U : Probe (P k I) p) (N : ℕ)
    (h : ∀ i : I, ∃ w : Ar U U (-1),
      (H U U).d (-1) w = ((MvPowerSeries.X i : P k I)^N) • idP U)
    (n : ℤ) :
    (IsLocalRing.maximalIdeal (P k I)) ^ Projector.step (Finset.univ : Finset I) N •
      (⊤ : Submodule (P k I) (DiagonalClasses.H (H U U) (n+1))) = ⊥ := by
  let V := DiagonalClasses.H (H U U) (n+1)
  have hbox : DiagonalPowerBoxes.powers k (Finset.univ : Finset I) N ≤
      (⊤ : Submodule (P k I) V).annihilator := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    obtain ⟨w,hw⟩ := h i
    refine Submodule.mem_annihilator.mpr (fun c _ => ?_)
    change ((MvPowerSeries.X i : P k I) ^ (N+1)) • c = 0
    rw [pow_succ',mul_smul,nativeScalarIdentityBoundary_killsClass21 U n _ w hw c,smul_zero]
  have hstep : (IsLocalRing.maximalIdeal (P k I)) ^
      Projector.step (Finset.univ : Finset I) N ≤
      DiagonalPowerBoxes.powers k (Finset.univ : Finset I) N := by
    rw [← Projector.maximal (k:=k) (I:=I)]
    exact Projector.small (k:=k) (Finset.univ : Finset I) N
  exact Submodule.le_annihilator_iff.mp (hstep.trans hbox)

#print axioms nativeScalarCoordinateBoundaries_totalJet21

end HigherReconstruction.PointRecovery.Morita.Z2
end
