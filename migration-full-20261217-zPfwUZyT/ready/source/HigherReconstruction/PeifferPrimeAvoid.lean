import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.Operations

/-! # Choosing a parameter on support of dimension at most one

The support dimension condition is expressed by the absence of two
strict inclusions of primes over the annihilator. The argument does
not use a preselected list of components or a proffered parameter.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series
open IsLocalRing
universe u
variable {T : Type u} [CommRing T]


theorem product_enlarge (J : Ideal T) {x y : T} (h : x*y ∈ J) :
    (J ⊔ Ideal.span {x}) * (J ⊔ Ideal.span {y}) ≤ J := by
  rw [Ideal.sup_mul,Ideal.mul_sup,Ideal.mul_sup,Ideal.span_singleton_mul_span_singleton]
  exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_right)
    (sup_le Ideal.mul_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr h))

theorem strict_enlarge (J : Ideal T) {x : T} (h : x ∉ J) : J < J ⊔ Ideal.span {x} :=
  lt_of_le_not_ge le_sup_left fun e =>
    h ((le_sup_right.trans e) (Ideal.subset_span (Set.mem_singleton _)))

variable [IsNoetherianRing T]

theorem by_primes (C : Ideal T → Prop) (top : C ⊤)
    (prime : ∀ P, P.IsPrime → C P)
    (split : ∀ J L M : Ideal T, J ≤ L → J ≤ M → L*M ≤ J → C L → C M → C J)
    (I : Ideal T) : C I := by
  by_contra bad
  obtain ⟨J,hJ,max⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian T T) {P | ¬ C P} ⟨I,bad⟩
  have larger (L : Ideal T) (h : J < L) : C L := by
    by_contra n
    exact max L n h
  apply hJ
  apply prime
  constructor
  · intro e
    exact hJ (e.symm ▸ top)
  · intro x y h
    by_contra! n
    exact hJ (split _ _ _ le_sup_left le_sup_left (product_enlarge J h)
      (larger _ (strict_enlarge _ n.1)) (larger _ (strict_enlarge _ n.2)))

variable [IsLocalRing T]

def DimOne (I : Ideal T) : Prop :=
  ∀ P Q : Ideal T, P.IsPrime → Q.IsPrime → I ≤ P → P < Q → Q = maximalIdeal T

def punctured (I : Ideal T) : Set (Ideal T) :=
  {P | P.IsPrime ∧ I ≤ P ∧ P ≠ maximalIdeal T}

theorem finite_punctured (I : Ideal T) (h : DimOne I) : (punctured I).Finite := by
  refine by_primes (fun J => I ≤ J → (punctured J).Finite) ?_ ?_ ?_ I le_rfl
  · intro _
    apply Set.finite_empty.subset
    rintro P ⟨hp,hP,_⟩
    exact False.elim (hp.ne_top (top_le_iff.mp hP))
  · intro P hp le
    apply (Set.finite_singleton P).subset
    rintro Q ⟨hq,pq,ne⟩
    exact Set.mem_singleton_iff.mpr
      (eq_of_le_of_not_lt pq (fun lt => ne (h P Q hp hq le lt))).symm
  · intro J L M jl jm lm hl hm ij
    apply ((hl (ij.trans jl)).union (hm (ij.trans jm))).subset
    rintro P ⟨hp,jp,np⟩
    rcases (hp.mul_le.mp (lm.trans jp)) with l|m
    · exact Or.inl ⟨hp,l,np⟩
    · exact Or.inr ⟨hp,m,np⟩

theorem contains_max_pow (I : Ideal T)
    (h : ∀ P : Ideal T, P.IsPrime → I ≤ P → P = maximalIdeal T) :
    ∃ n : ℕ, maximalIdeal T ^ n ≤ I := by
  refine by_primes (fun J => (∀ P : Ideal T, P.IsPrime → J ≤ P → P = maximalIdeal T) →
    ∃ n : ℕ, maximalIdeal T ^ n ≤ J) ?_ ?_ ?_ I h
  · exact fun _ => ⟨0,le_top⟩
  · intro P hp hP
    exact ⟨1,by rw [pow_one,hP P hp le_rfl]⟩
  · intro J L M jl jm lm hl hm hj
    obtain ⟨l,le⟩ := hl (fun P hp lp => hj P hp (jl.trans lp))
    obtain ⟨m,me⟩ := hm (fun P hp mp => hj P hp (jm.trans mp))
    exact ⟨l+m,by rw [pow_add]; exact (Ideal.mul_mono le me).trans lm⟩

theorem parameter_exists (I : Ideal T) (h : DimOne I) :
    ∃ t ∈ maximalIdeal T, ∃ n : ℕ, maximalIdeal T ^ n ≤ I ⊔ Ideal.span {t} := by
  have avoid : ¬ (maximalIdeal T : Set T) ⊆ ⋃ P ∈ punctured I, (P : Set T) := by
    intro e
    obtain ⟨P,⟨hp,_,ne⟩,le⟩ := (Ideal.subset_union_prime_finite
      (f:=id) (finite_punctured I h) ⊥ ⊥ (fun _ h _ _ => h.1)).mp e
    exact ne (le_antisymm (le_maximalIdeal_of_isPrime P) le)
  obtain ⟨t,ht,out⟩ := Set.not_subset.mp avoid
  refine ⟨t,ht,contains_max_pow _ ?_⟩
  intro P hp le
  by_contra ne
  apply out
  exact Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr
    ⟨⟨hp,le_sup_left.trans le,ne⟩,
      (le_sup_right.trans le) (Ideal.subset_span (Set.mem_singleton _))⟩⟩

#print axioms finite_punctured
#print axioms parameter_exists
end HigherReconstruction.ResidueDual.Series

