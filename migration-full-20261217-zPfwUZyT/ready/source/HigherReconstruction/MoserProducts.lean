import HigherReconstruction.MoserHomogeneous
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Products and actual commutators in the completed free algebra

The product concatenates words and convolves the nonnegative weights.
In particular the subspace used for cyclic equality really is the
closure of the span of *all* commutators, not only a formal relation
on lists of arrows.
-/

noncomputable section
namespace HigherReconstruction.Moser

open Finset

variable {k X : Type*} [Field k] {w : X → ℕ}

theorem word_ind {R : Poly k X → Prop}
    (one : ∀ u, R (word k u)) (zero : R 0)
    (add : ∀ p q, R p → R q → R (p + q))
    (smul : ∀ a : k, ∀ p, R p → R (a • p)) (p : Poly k X) : R p := by
  induction p using Finsupp.induction_linear with
  | zero => exact zero
  | add p q hp hq => exact add p q hp hq
  | single u a => simpa [word, Finsupp.smul_single] using smul a _ (one u)

/-- Ordinary multiplication of two noncommutative polynomials. -/
def cat (k X : Type*) [Field k] : Poly k X →ₗ[k] Poly k X →ₗ[k] Poly k X :=
  Finsupp.linearCombination k (fun u =>
    Finsupp.linearCombination k (fun v => word k (u ++ v)))

@[simp] theorem cat_word (u v : List X) :
    cat k X (word k u) (word k v) = word k (u ++ v) := by
  simp [cat, word]

@[simp] theorem cat_letter (i : X) (p : Poly k X) :
    cat k X (word k [i]) p = pre k i p := by
  induction p using word_ind with
  | one u => rw [cat_word, pre_word]; rfl
  | zero => simp
  | add _ _ hp hq => rw [map_add, map_add, hp, hq]
  | smul _ _ hp => rw [map_smul, map_smul, hp]

theorem cat_trace (p q : Poly k X) :
    trace k X (cat k X p q) = trace k X (cat k X q p) := by
  induction p using word_ind with
  | one u =>
    induction q using word_ind with
    | one v => rw [cat_word, cat_word, rotate u v]
    | zero => simp
    | add _ _ hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | smul _ _ hp => simp only [map_smul, LinearMap.smul_apply, hp]
  | zero => simp
  | add _ _ hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | smul _ _ hp => simp only [map_smul, LinearMap.smul_apply, hp]

theorem cat_assoc (p q r : Poly k X) :
    cat k X (cat k X p q) r = cat k X p (cat k X q r) := by
  induction p using word_ind with
  | one u =>
    induction q using word_ind with
    | one v =>
      induction r using word_ind with
      | one z => simp only [cat_word, List.append_assoc]
      | zero => simp
      | add _ _ hp hq => simp only [map_add, hp, hq]
      | smul _ _ hp => simp only [map_smul, hp]
    | zero => simp
    | add _ _ hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | smul _ _ hp => simp only [map_smul, LinearMap.smul_apply, hp]
  | zero => simp
  | add _ _ hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | smul _ _ hp => simp only [map_smul, LinearMap.smul_apply, hp]

theorem cat_mem {p q : Poly k X} {a b : ℕ}
    (hp : p ∈ homogeneous k w a) (hq : q ∈ homogeneous k w b) :
    cat k X p q ∈ homogeneous k w (a + b) := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨u, hu, rfl⟩ := h
    induction hq using Submodule.span_induction with
    | mem q h =>
      obtain ⟨v, hv, rfl⟩ := h
      rw [cat_word]
      exact word_mem w _ (by rw [wt_append, hu, hv])
    | zero => simp
    | add _ _ _ _ h₁ h₂ =>
      rw [map_add]
      exact (homogeneous k w _).add_mem h₁ h₂
    | smul a _ _ h =>
      rw [map_smul]
      exact (homogeneous k w _).smul_mem a h
  | zero => simp
  | add _ _ _ _ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply]
    exact (homogeneous k w _).add_mem h₁ h₂
  | smul c _ _ h =>
    rw [map_smul, LinearMap.smul_apply]
    exact (homogeneous k w _).smul_mem c h

/-- Product by convolution. The Graded condition is preserved. -/
def times (P Q : Series k X) : Series k X :=
  fun d => ∑ ij ∈ antidiagonal d, cat k X (P ij.1) (Q ij.2)

theorem Graded.times {P Q : Series k X} (hp : Graded w P) (hq : Graded w Q) :
    Graded w (Moser.times P Q) := by
  intro d
  apply (homogeneous k w d).sum_mem
  intro ij hij
  have h := cat_mem (hp ij.1) (hq ij.2)
  rw [mem_antidiagonal.mp hij] at h
  exact h

theorem trace_times (P Q : Series k X) (d : ℕ) :
    trace k X (times P Q d) = trace k X (times Q P d) := by
  unfold times
  rw [map_sum, map_sum, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl (fun ij _ => cat_trace _ _)

/-- Reindex a finite triple convolution without any rearrangement of
infinite sums. Peel off the terms with first component zero. -/
theorem triple_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → ℕ → M) :
    (∑ ij ∈ antidiagonal n, ∑ ab ∈ antidiagonal ij.1, f ab.1 ab.2 ij.2) =
    ∑ ij ∈ antidiagonal n, ∑ bc ∈ antidiagonal ij.2, f ij.1 bc.1 bc.2 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    conv_lhs =>
      arg 2
      arg 2
      ext ij
      rw [Finset.Nat.sum_antidiagonal_succ]
    rw [Finset.sum_add_distrib, ← add_assoc]
    refine congrArg₂ (· + ·) ?_ (ih (fun a b c => f (a+1) b c))
    rw [Finset.Nat.sum_antidiagonal_succ]

theorem times_assoc (P Q R : Series k X) :
    times (times P Q) R = times P (times Q R) := by
  funext n
  unfold times
  simp only [map_sum, LinearMap.sum_apply, cat_assoc]
  exact triple_sum n (fun a b c => cat k X (P a) (cat k X (Q b) (R c)))

theorem times_put (a b : ℕ) (p q : Poly k X) :
    times (put a p) (put b q) = put (a + b) (cat k X p q) := by
  funext d
  unfold times
  by_cases he : d = a + b
  · subst d
    rw [Finset.sum_eq_single_of_mem (a,b) (mem_antidiagonal.mpr rfl)]
    · simp
    · intro ij _ hne
      by_cases ha : ij.1 = a
      · have hb : ij.2 ≠ b := fun hb => hne (Prod.ext ha hb)
        simp [hb]
      · simp [ha]
  · rw [put_at, if_neg he]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hi := mem_antidiagonal.mp hij
    by_cases ha : ij.1 = a
    · have hb : ij.2 ≠ b := by omega
      simp [hb]
    · simp [ha]

theorem times_arrow (i : X) (P : Series k X) :
    times (put (w i) (word k [i])) P = arrowTimes w i P := by
  funext d
  unfold times arrowTimes
  split
  next h =>
    rw [Finset.sum_eq_single_of_mem (w i, d - w i)
      (mem_antidiagonal.mpr (Nat.add_sub_of_le h))]
    · simp
    · intro ij hij hne
      have he := mem_antidiagonal.mp hij
      have hi : ij.1 ≠ w i := fun e => hne (Prod.ext e (by omega))
      simp [hi]
  next h =>
    refine Finset.sum_eq_zero fun ij hij => ?_
    have he := mem_antidiagonal.mp hij
    have hi : ij.1 ≠ w i := by omega
    simp [hi]

#print axioms times_assoc
#print axioms trace_times
#print axioms times_put
#print axioms times_arrow


/-- Commutator span allowing arbitrary genuine series as both arguments. -/
def allComms (k : Type*) [Field k] (w : X → ℕ) : Submodule k (Series k X) :=
  Submodule.span k {P | ∃ F G, Graded w F ∧ Graded w G ∧
    P = times F G - times G F}

theorem allComms_graded {P : Series k X} (h : P ∈ allComms k w) : Graded w P := by
  induction h using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨F, G, hf, hg, rfl⟩ := hm
    exact (hf.times hg).sub (hg.times hf)
  | zero => exact fun d => (homogeneous k w d).zero_mem
  | add _ _ _ _ h₁ h₂ => exact fun d => (homogeneous k w d).add_mem (h₁ d) (h₂ d)
  | smul a _ _ h => exact fun d => (homogeneous k w d).smul_mem a (h d)

theorem allComms_piece {P : Series k X} (h : P ∈ allComms k w) (d : ℕ) :
    trace k X (P d) = 0 := by
  induction h using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨F, G, _, _, rfl⟩ := hm
    rw [Pi.sub_apply, map_sub, trace_times F G, sub_self]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [Pi.add_apply, map_add, h₁, h₂, add_zero]
  | smul _ _ _ h => rw [Pi.smul_apply, map_smul, h, smul_zero]

theorem wordComms_le : wordComms k w ≤ allComms k w := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u, v, rfl⟩
  apply Submodule.subset_span
  refine ⟨put (wt w u) (word k u), put (wt w v) (word k v),
    put_graded (word_mem w _ rfl), put_graded (word_mem w _ rfl), ?_⟩
  rw [times_put, times_put, cat_word, cat_word, wt_append, add_comm (wt w v)]
  funext n
  by_cases e : n = wt w u + wt w v <;> simp [e]

/-- Passing from word pairs to arbitrary series introduces no additional
relations after taking the arrow closure. -/
theorem cyclic_iff_all [Fintype X] (hw : ∀ i, 0 < w i)
    {P Q : Series k X} (hp : Graded w P) (hq : Graded w Q) :
    (∀ d, trace k X (P d) = trace k X (Q d)) ↔
      ArrowApprox w (allComms k w) (P - Q) := by
  constructor
  · intro h N
    obtain ⟨R, hr, e⟩ := (cyclic_iff hw hp hq).mp h N
    exact ⟨R, wordComms_le hr, e⟩
  · intro h d
    have he := (approx_iff hw (fun _ hr => allComms_graded hr) (hp.sub hq)).mp h
    obtain ⟨R, hr, e⟩ := he (d+1)
    apply sub_eq_zero.mp
    rw [← map_sub, ← Pi.sub_apply, ← e d (Nat.lt_succ_self d)]
    exact allComms_piece hr d

/-- Algebraic product of the augmentation ideal with I in the completed
algebra. The span is finite: there is no topological closure here. -/
def nI (w : X → ℕ) (I : Submodule k (Series k X)) : Submodule k (Series k X) :=
  Submodule.span k {P | ∃ a b, Graded w a ∧ a 0 = 0 ∧ b ∈ I ∧ P = times a b}

theorem nI_graded {I : Submodule k (Series k X)} (hi : ∀ Q ∈ I, Graded w Q)
    {P : Series k X} (hp : P ∈ nI w I) : Graded w P := by
  induction hp using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨a, b, ha, _, hb, rfl⟩ := hm
    exact ha.times (hi b hb)
  | zero => exact fun d => (homogeneous k w d).zero_mem
  | add _ _ _ _ h₁ h₂ => exact fun d => (homogeneous k w d).add_mem (h₁ d) (h₂ d)
  | smul a _ _ h => exact fun d => (homogeneous k w d).smul_mem a (h d)

def PiNI (w : X → ℕ) (I : Submodule k (Series k X)) (P : Series k X) : Prop :=
  ∃ Q ∈ nI w I, ArrowApprox w (allComms k w) (P - Q)

theorem InArrowImage.toPiNI [Fintype X] (hw : ∀ i, 0 < w i)
    {I : Submodule k (Series k X)} {P : Series k X} (h : InArrowImage w I P) :
    PiNI w I P := by
  obtain ⟨b, hb, hsum⟩ := h
  refine ⟨∑ i, arrowTimes w i (b i), ?_, ?_⟩
  · apply (nI w I).sum_mem
    intro i _
    apply Submodule.subset_span
    refine ⟨put (w i) (word k [i]), b i,
      put_graded (word_mem w _ (by simp [wt])), ?_, hb i, (times_arrow i (b i)).symm⟩
    rw [put_at, if_neg (Nat.ne_of_lt (hw i))]
  · intro N
    obtain ⟨R, hr, e⟩ := hsum N
    exact ⟨R, wordComms_le hr, e⟩

#print axioms cyclic_iff_all
#print axioms InArrowImage.toPiNI

end HigherReconstruction.Moser
