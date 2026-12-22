import HigherReconstruction.CompletedBarFiniteModuleJets
import HigherReconstruction.CompletedBarFiniteRingJets
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# §§2 and 4: a finite module over a Noetherian local ring

The residue algebra is required to be finite-dimensional over k.
We test support by primes containing the actual annihilator. The hard
directions are proved: k-finiteness forces a power of the maximal ideal
to kill the module by dimension descent and Nakayama, while closed
support gives a uniform power by finite generation. The zero module
is included; we require containment, not equality, of supports.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z
namespace Support
open CompletedBarAdicTower CompletedBarFiniteModuleJets CompletedBarFiniteRingJets
open scoped Pointwise

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]

def locus (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] : Set (Ideal R) :=
  {p | p.IsPrime ∧ (⊤ : Submodule R M).annihilator ≤ p}

theorem power_in {I J : Ideal R} (fg : I.FG) (h : I ≤ J.radical) :
    ∃ n : ℕ, I ^ n ≤ J := by
  revert h
  apply Submodule.fg_induction R R (fun L : Ideal R => L ≤ J.radical → ∃ n : ℕ, L ^ n ≤ J)
    _ _ I fg
  · intro x t
    have a : x ∈ J.radical := t (Submodule.subset_span (Set.mem_singleton x))
    obtain ⟨n,hn⟩ := a
    refine ⟨n,?_⟩
    rw [Ideal.submodule_span_eq,Ideal.span_singleton_pow]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hn)
  · intro A B l r t
    obtain ⟨a,ha⟩ := l (le_sup_left.trans t)
    obtain ⟨b,hb⟩ := r (le_sup_right.trans t)
    exact ⟨a+b,Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le ha hb)⟩

variable [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R M]
local notation "m" => IsLocalRing.maximalIdeal R

omit [Module.Finite R M] in
theorem power_of_closed (h : locus R M ⊆ {m}) :
    ∃ n : ℕ, m ^ n • (⊤ : Submodule R M) = ⊥ := by
  have z : m ≤ (⊤ : Submodule R M).annihilator.radical := by
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    intro p hp
    have e : p = m := h (show p ∈ locus R M from ⟨hp.2,hp.1⟩)
    exact le_of_eq e.symm
  obtain ⟨n,hn⟩ := power_in (IsNoetherian.noetherian m) z
  exact ⟨n,Submodule.le_annihilator_iff.mp hn⟩

omit [Module.Finite R M] [IsNoetherianRing R] in
theorem closed_of_power {n : ℕ} (h : m ^ n • (⊤ : Submodule R M) = ⊥) :
    locus R M ⊆ {m} := by
  rintro p ⟨prime,hp⟩
  have l : m ^ n ≤ p := (Submodule.le_annihilator_iff.mpr h).trans hp
  have z : m ≤ p := by
    intro x hx
    apply prime.mem_of_pow_mem n
    exact l (Ideal.pow_mem_pow hx n)
  exact le_antisymm (IsLocalRing.le_maximalIdeal prime.ne_top) z

theorem power_of_finite (fin : FiniteDimensional k M) :
    ∃ n : ℕ, m ^ n • (⊤ : Submodule R M) = ⊥ := by
  classical
  let P (n : ℕ) := m ^ n • (⊤ : Submodule R M)
  let d (n : ℕ) := Module.finrank k ((P n).restrictScalars k)
  have ex : ∃ r : ℕ, ∃ n, d n = r := ⟨d 0,0,rfl⟩
  obtain ⟨n,hn⟩ := Nat.find_spec ex
  have le : P (n+1) ≤ P n := Submodule.pow_smul_top_le m M (Nat.le_succ n)
  have le' : (P (n+1)).restrictScalars k ≤ (P n).restrictScalars k := le
  have h : d n ≤ d (n+1) := hn.trans_le (Nat.find_min' ex ⟨n+1,rfl⟩)
  have he := Submodule.eq_of_le_of_finrank_le le' h
  have h₁ : P n ≤ P (n+1) := he.ge
  have h₂ : m ≤ Ring.jacobson R := by
    rw [← Ideal.jacobson_bot]
    exact IsLocalRing.maximalIdeal_le_jacobson _
  refine ⟨n,(IsNoetherian.noetherian (P n)).eq_bot_of_le_jacobson_smul ?_⟩
  have w : P (n+1) = m • P n := by
    dsimp only [P]
    rw [pow_succ',mul_smul]
  rw [w] at h₁
  exact h₁.trans (Submodule.smul_mono h₂ le_rfl)

theorem finite_of_power [FiniteDimensional k (R ⧸ m)] {n : ℕ}
    (h : m ^ n • (⊤ : Submodule R M) = ⊥) : FiniteDimensional k M := by
  letI : FiniteDimensional k (R ⧸ m ^ n) := finite_ring_jets m n
  letI := finite_dimensional_module_quotient k R M m n
  apply FiniteDimensional.of_injective ((ModulePower R M m n).mkQ.restrictScalars k)
  apply (injective_iff_map_eq_zero _).mpr
  intro x t
  have hx := (Submodule.Quotient.mk_eq_zero (ModulePower R M m n)).mp t
  change x ∈ m ^ n • (⊤ : Submodule R M) at hx
  rwa [h,Submodule.mem_bot] at hx

theorem finite_iff_closed [FiniteDimensional k (R ⧸ m)] :
    FiniteDimensional k M ↔ locus R M ⊆ {m} := by
  constructor
  · intro t
    obtain ⟨n,hn⟩ := power_of_finite (R:=R) (k:=k) t
    exact closed_of_power hn
  · intro t
    obtain ⟨n,hn⟩ := power_of_closed t
    exact finite_of_power hn

end Support

end HigherReconstruction.Periodic
