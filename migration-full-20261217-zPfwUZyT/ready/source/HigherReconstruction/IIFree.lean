import HigherReconstruction.GMFinite

/-!
# Coordinates of a finite free double-dual vector, without any Ext hypothesis
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing Module
open scoped Classical
universe u
set_option maxRecDepth 4800
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 45000
variable {S R M N : Type u} [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {m n : ℕ} 


namespace Double
/-- Explicit coefficients of a finite free covector. -/
theorem expand (f : Dual R (Fin m → R)) : f = ∑ i : Fin m,
    f (Pi.single i (1:R)) • (LinearMap.proj i : Dual R (Fin m → R)) := by
  apply LinearMap.ext
  intro y
  have split : ∑ i : Fin m, y i • (Pi.single i (1:R) : Fin m → R) = y := by
    apply Eq.trans _ (Finset.univ_sum_single y)
    apply Finset.sum_congr rfl
    intro j _
    funext a
    by_cases h : a = j
    · subst a;simp
    · simp [Pi.single_eq_of_ne h]
  calc
    f y = f (∑ i : Fin m, y i • (Pi.single i (1:R) : Fin m → R)) := congrArg f split.symm
    _ = _ := by
      rw [map_sum,LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
      rfl

theorem finite (R : Type u) [CommRing R] (m : ℕ) : IsReflexive R (Fin m → R) := by
  constructor
  constructor
  · intro x y e
    funext i
    exact LinearMap.congr_fun e (LinearMap.proj i)
  · intro φ
    refine ⟨(fun i => φ (LinearMap.proj i)),LinearMap.ext fun f => ?_⟩
    rw [expand f,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul]
    rfl

#print axioms expand
#print axioms finite
end Double

end HigherReconstruction.FiniteQuotient.Recognition.Periodic

