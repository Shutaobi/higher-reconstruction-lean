import HigherReconstruction.DiagonalBRTVNormalization
import Mathlib.RingTheory.AdicCompletion.Basic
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

/-- A uniform but non-sharp bound for cofinality of separate
coordinate powers and powers of the maximal ideal. -/
def step (s : Finset I) (r : ℕ) := (s.card+1)*(r+1)

theorem small (s : Finset I) (r : ℕ) :
    (powers k s 0) ^ step s r ≤ powers k s r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [powers_empty,step,Finset.card_empty,zero_add,one_mul]
    exact Ideal.pow_le_self (Nat.succ_ne_zero _)
  | @insert i s hi ih =>
    rw [powers_insert,powers_insert,step,Finset.card_insert_of_notMem hi,
      add_mul,one_mul,add_comm ((s.card+1)*(r+1)),zero_add,pow_one]
    refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le_sup ?_ ih)
    rw [Ideal.span_singleton_pow]

theorem big (s : Finset I) (r : ℕ) :
    powers k s r ≤ (powers k s 0)^r := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i,hi,rfl⟩
  have h : (X i : R k I) ∈ powers k s 0 :=
    Ideal.subset_span ⟨i,hi,by simp⟩
  exact (Ideal.pow_le_pow_right (Nat.le_succ r)) (Ideal.pow_mem_pow h _)

theorem step_ge (s : Finset I) (r : ℕ) : r ≤ step s r :=
  le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (by omega))

theorem step_step (s : Finset I) (r : ℕ) : step s r ≤ step s (r+1) :=
  Nat.mul_le_mul_left _ (Nat.le_succ _)

#print axioms small
#print axioms big

end HigherReconstruction.PointRecovery.Projector
end
