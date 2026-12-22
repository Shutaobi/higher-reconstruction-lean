import HigherReconstruction.FJLift
import HigherReconstruction.FJReduce

/-!
# Residue dimension and regular systems over Noetherian local rings
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {S M N F G X Y Z : Type u} [CommRing S] [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N] [AddCommGroup F] [Module S F]
  [AddCommGroup G] [Module S G] [AddCommGroup X] [Module S X]
  [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]


namespace Depth
variable [IsLocalRing S] [IsNoetherianRing S]

theorem system_of_bound {n : ℕ} (b : Bound S n (S ⧸ maximalIdeal S)) :
    ∃ l : List S, l.length ≤ n ∧ ideal l = maximalIdeal S ∧ Weak S l := by
  induction n generalizing S with
  | zero =>
    rw [Bound] at b
    exact ⟨[],le_rfl,(field_of_free b).symm,trivial⟩
  | succ n ih =>
    by_cases h : maximalIdeal S = ⊥
    · exact ⟨[],Nat.zero_le _,h.symm,trivial⟩
    obtain ⟨x,hx,h₂,reg⟩ := first_parameter h b
    letI := quotient_local hx
    letI := isNoetherianRing_of_surjective _ _ _ (hyperplane reg).onto
    obtain ⟨l,hL,gen,hr⟩ := ih (step_residue hx h₂ reg b)
    obtain ⟨s,he,hs,hW⟩ := (hyperplane reg).lift_maximal l gen hr
    exact ⟨s,by rw [he];exact Nat.succ_le_succ hL,hs,hW⟩

theorem all_modules [Module.Finite S M] {n : ℕ} {l : List S} (hl : l.length ≤ n)
    (h : ideal l = maximalIdeal S) (r : Weak S l) : Bound S n M := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl
  induction t generalizing M with
  | zero => exact dimension _ h r
  | succ t ih =>
    rw [Nat.add_succ,Bound]
    intro N F _ _ _ _ _ _ _ _
    exact ih (M:=N) (Nat.le_add_right _ _)

theorem serre (n : ℕ) :
    Resolution S S (S ⧸ maximalIdeal S) n ↔
      ∃ l : List S, l.length ≤ n ∧ ideal l = maximalIdeal S ∧ Weak S l := by
  refine ⟨fun h => system_of_bound (bound_of_res h),?_⟩
  rintro ⟨_,hL,h,r⟩
  exact resolve_bound (all_modules hL h r)

theorem residue_to_finite [Module.Finite S M] {n : ℕ}
    (h : Resolution S S (S ⧸ maximalIdeal S) n) : Resolution S S M n := by
  obtain ⟨_,hL,gen,r⟩ := (serre n).mp h
  exact resolve_bound (all_modules hL gen r)

#print axioms serre
#print axioms residue_to_finite
end Depth
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

