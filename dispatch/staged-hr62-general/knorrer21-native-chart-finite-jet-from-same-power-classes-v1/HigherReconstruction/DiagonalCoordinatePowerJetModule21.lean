import HigherReconstruction.DiagonalBRTVComplete
import HigherReconstruction.HHPeriodSupport

/-! A finite family of separate coordinate powers killing one module
gives a genuine total-degree jet quotient action. The comparison on
the carrier is the native module quotient projection. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Projector
open FormalDiagonalHessian DiagonalPowerBoxes
open scoped Pointwise
universe u
variable {k I M : Type u} [Field k] [Fintype I] [AddCommGroup M] [Module (P k I) M]

abbrev coordinatePowerJetOrder21 (e : I → ℕ) : ℕ :=
  step (Finset.univ : Finset I) (Finset.univ.sup e)

theorem coordinatePowerJet_modulePower_eq_bot21 (e : I → ℕ)
    (h : ∀ i (x : M), ((MvPowerSeries.X i : P k I) ^ e i) • x = 0) :
    ((IsLocalRing.maximalIdeal (P k I)) ^ coordinatePowerJetOrder21 e) •
      (⊤ : Submodule (P k I) M) = ⊥ := by
  let r : ℕ := Finset.univ.sup e
  have hkill (i : I) (x : M) : ((MvPowerSeries.X i : P k I) ^ (r+1)) • x = 0 := by
    have hi : e i ≤ r := Finset.le_sup (Finset.mem_univ i)
    have hj : e i ≤ r+1 := hi.trans (Nat.le_succ r)
    calc
      _ = ((MvPowerSeries.X i : P k I) ^ ((r+1-e i)+e i)) • x := by
        rw [Nat.sub_add_cancel hj]
      _ = 0 := by rw [pow_add,mul_smul,h i x,smul_zero]
  have hspan : powers k (Finset.univ : Finset I) r ≤ (⊤ : Submodule (P k I) M).annihilator := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    exact (Submodule.mem_annihilator).mpr (fun x _ => hkill i x)
  have hl : (IsLocalRing.maximalIdeal (P k I)) ^ coordinatePowerJetOrder21 e ≤
      powers k (Finset.univ : Finset I) r := by
    rw [← maximal (k:=k) (I:=I)]
    exact small (k:=k) (Finset.univ : Finset I) r
  exact Submodule.le_annihilator_iff.mp (hl.trans hspan)

theorem coordinatePowerJet_reduction_bijective21 (e : I → ℕ)
    (h : ∀ i (x : M), ((MvPowerSeries.X i : P k I) ^ e i) • x = 0) :
    Function.Bijective (CompletedBarFiniteModuleJets.moduleReduction (P k I) M
      (IsLocalRing.maximalIdeal (P k I)) (coordinatePowerJetOrder21 e)) := by
  let W : Submodule (P k I) M :=
    CompletedBarAdicTower.ModulePower (P k I) M (IsLocalRing.maximalIdeal (P k I))
      (coordinatePowerJetOrder21 e)
  have he : W = ⊥ := coordinatePowerJet_modulePower_eq_bot21 e h
  have hi : Function.Injective W.mkQ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hx' := (Submodule.Quotient.mk_eq_zero W).mp hx
    rwa [he, Submodule.mem_bot] at hx'
  exact ⟨hi, W.mkQ_surjective⟩

#print axioms coordinatePowerJet_modulePower_eq_bot21
#print axioms coordinatePowerJet_reduction_bijective21
end HigherReconstruction.PointRecovery.Projector
end
