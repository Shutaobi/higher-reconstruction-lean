import HigherReconstruction.GZAdicRadical
noncomputable section
namespace HigherReconstruction.PCDual.GZ.AdicRadical
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (I : Ideal R)

set_option maxHeartbeats 1000000

def jetIdeal (n : ℕ) : Ideal A where
  carrier := (level I n : Submodule R A)
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' := by intro a x h; change a*x ∈ level I n; exact left I h a

instance jetTwo (n : ℕ) : (jetIdeal I (A:=A) n).IsTwoSided :=
  ⟨fun b h => right I h b⟩

abbrev radical (A : Type*) [Ring A] : Ideal A :=
  (TwoSidedIdeal.jacobson (⊥ : TwoSidedIdeal A)).asIdeal

theorem jet_inclusion [IsAdicComplete I A] : jetIdeal I 1 ≤ radical A :=
  fun _ h => TwoSidedIdeal.mem_asIdeal.mpr (inclusion I h)

theorem jet_pow (n : ℕ) : jetIdeal I n = (jetIdeal I (A:=A) 1)^n := by
  induction n with
  | zero => rw [Submodule.pow_zero]; ext x; change x ∈ level I 0 ↔ x ∈ (1 : Ideal A); simp [level,Ideal.one_eq_top]
  | succ n ih =>
    rw [Submodule.pow_succ,← ih]
    apply le_antisymm
    · intro x h
      have hx : x ∈ (I^n) • ((I^1) • ⊤ : Submodule R A) := by
        rw [← Submodule.mul_smul,← pow_add]; exact h
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro r hr a ha
        rw [Algebra.smul_def]
        have hscalar : algebraMap R A r ∈ jetIdeal I n := by
          change algebraMap R A r ∈ level I n
          have ht : r • (1:A) ∈ level I n := Submodule.smul_mem_smul hr Submodule.mem_top
          simpa only [Algebra.smul_def,mul_one] using ht
        exact Ideal.mul_mem_mul hscalar ha
      · intro a b ha hb
        exact Ideal.add_mem _ ha hb
    · exact Ideal.mul_le.mpr (fun _ hx _ hy => times I hx hy)

theorem cofinal [IsAdicComplete I A] (N : ℕ)
    (h : (radical A)^N ≤ jetIdeal I 1) (r : ℕ) :
    (radical A)^(N*r) ≤ jetIdeal I r ∧ jetIdeal I r ≤ (radical A)^r := by
  rw [jet_pow]
  constructor
  · induction r with
    | zero => rw [Nat.mul_zero, Submodule.pow_zero, Submodule.pow_zero]
    | succ r ih =>
      rw [Nat.mul_succ,Ideal.IsTwoSided.pow_add,Submodule.pow_succ]
      exact Ideal.mul_mono ih h
  · exact Ideal.pow_right_mono (jet_inclusion I) r

#print axioms jet_pow
#print axioms cofinal
end HigherReconstruction.PCDual.GZ.AdicRadical

