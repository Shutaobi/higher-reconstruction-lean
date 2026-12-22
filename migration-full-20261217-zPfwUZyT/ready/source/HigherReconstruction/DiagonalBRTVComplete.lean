import HigherReconstruction.DiagonalBRTVAdic
noncomputable section
namespace HigherReconstruction.PointRecovery.Projector
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect LaurentEvaluateOne
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ} {U V L K : Probe (R k I) p}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000


universe w
variable {M : Type w} [AddCommGroup M] [Module (R k I) M]

variable [Fintype I]
abbrev maxCoord (k I : Type*) [Field k] [Fintype I] := powers k (Finset.univ : Finset I) 0
abbrev adic (k I : Type*) [Field k] [Fintype I] (M : Type*) [AddCommGroup M] [Module (R k I) M]
    (n : ℕ) : Submodule (R k I) M := (maxCoord k I)^n • (⊤ : Submodule (R k I) M)

theorem maximal : maxCoord k I = IsLocalRing.maximalIdeal (R k I) := by
  ext x
  exact (DiagonalResidue.zero_box _).trans
    (Characteristic.K.HExt.Polar.BRTV.Fibre.max_iff x).symm

theorem box_lower (r : ℕ) :
    adic k I M (step (Finset.univ : Finset I) r) ≤ cut k M (Finset.univ : Finset I) r :=
  Submodule.smul_mono (small _ _) le_rfl

theorem box_upper (r : ℕ) : cut k M (Finset.univ : Finset I) r ≤ adic k I M r :=
  Submodule.smul_mono (big _ _) le_rfl

theorem complete (b : Module.Basis B (R k I) M) : IsAdicComplete (maxCoord k I) M where
  haus' x h := by
    apply cut_separated b
    intro r
    apply box_lower r
    simpa only [SModEq.sub_mem,sub_zero] using h (step (Finset.univ : Finset I) r)
  prec' f h := by
    let d := step (Finset.univ : Finset I)
    obtain ⟨x,hx⟩ := cut_glue b (fun n => f (d n)) (by
      intro r
      exact box_lower r (SModEq.sub_mem.mp (h (step_step _ r)).symm))
    refine ⟨x,fun n => (h (step_ge (Finset.univ : Finset I) n)).trans ?_⟩
    exact (SModEq.sub_mem.mpr (box_upper n (hx n))).symm

theorem base_complete (k I : Type*) [Field k] [Fintype I] :
    IsAdicComplete (IsLocalRing.maximalIdeal (R k I)) (R k I) := by
  rw [← maximal]
  exact complete (Module.Basis.singleton Unit (R k I))

#print axioms complete
#print axioms base_complete
end HigherReconstruction.PointRecovery.Projector
end
