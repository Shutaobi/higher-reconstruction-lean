import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The cyclic Euler argument in §7.2 (Corollary 7.3)

We use words, not commutative monomials. A polynomial is a finite linear
combination of words; the completed space consists of sequences of
polynomials with the indicated weights. A cut at an occurrence of i
deletes i and concatenates the suffix *before* the prefix. No identity
about cyclic derivatives or the topology is postulated.
-/

noncomputable section
namespace HigherReconstruction.Moser

abbrev Poly (k X : Type*) [Zero k] := List X →₀ k
abbrev Series (k X : Type*) [Zero k] := ℕ → Poly k X

variable {X k : Type*} [Field k]

/-- Basis vector of the word u. -/
def word (k : Type*) [Field k] (u : List X) : Poly k X := Finsupp.single u 1

def wt (w : X → ℕ) : List X → ℕ
  | [] => 0
  | x :: u => w x + wt w u

@[simp] theorem wt_append (w : X → ℕ) (u v : List X) :
    wt w (u ++ v) = wt w u + wt w v := by
  induction u with
  | nil => simp [wt]
  | cons x u ih => simp [wt, ih, add_assoc]

def homogeneous (k : Type*) [Field k] (w : X → ℕ) (d : ℕ) : Submodule k (Poly k X) :=
  Submodule.span k {p | ∃ u, wt w u = d ∧ p = word k u}

def Graded (w : X → ℕ) (P : Series k X) : Prop := ∀ d, P d ∈ homogeneous k w d

theorem word_mem (w : X → ℕ) (u : List X) {d : ℕ} (h : wt w u = d) :
    word k u ∈ homogeneous k w d :=
  Submodule.subset_span ⟨u, h, rfl⟩

def comm (k X : Type*) [Field k] : Submodule k (Poly k X) :=
  Submodule.span k {p | ∃ u v, p = word k (u ++ v) - word k (v ++ u)}

abbrev Cyc (k X : Type*) [Field k] := Poly k X ⧸ comm k X

def trace (k X : Type*) [Field k] : Poly k X →ₗ[k] Cyc k X := (comm k X).mkQ

theorem rotate (u v : List X) :
    trace k X (word k (u ++ v)) = trace k X (word k (v ++ u)) :=
  (Submodule.Quotient.eq (comm k X)).mpr (Submodule.subset_span ⟨u, v, rfl⟩)

/-- Left multiplication by the arrow i. -/
def pre (k : Type*) [Field k] (i : X) : Poly k X →ₗ[k] Poly k X :=
  Finsupp.linearCombination k (fun u => word k (i :: u))

@[simp] theorem pre_word (i : X) (u : List X) :
    pre k i (word k u) = word k (i :: u) := by
  simp [word, pre]

/-- Iterate through u; a is the part already scanned, in its original order. -/
def cuts (k : Type*) [Field k] [DecidableEq X] (i : X) : List X → List X → Poly k X
  | [], _ => 0
  | x :: u, a =>
      (if i = x then word k (u ++ a) else 0) + cuts k i u (a ++ [x])

variable [DecidableEq X]

theorem cuts_append (i : X) (u v a : List X) :
    cuts k i (u ++ v) a = cuts k i u (v ++ a) + cuts k i v (a ++ u) := by
  induction u generalizing a with
  | nil => simp [cuts]
  | cons x u ih => simp [cuts, ih, List.append_assoc, add_assoc]

theorem cuts_rotate (i : X) (u v : List X) :
    cuts k i (u ++ v) [] = cuts k i (v ++ u) [] := by
  rw [cuts_append, cuts_append i v u]
  simp [add_comm]

def deriv (k : Type*) [Field k] (i : X) : Poly k X →ₗ[k] Poly k X :=
  Finsupp.linearCombination k (fun u => cuts k i u [])

@[simp] theorem deriv_word (i : X) (u : List X) :
    deriv k i (word k u) = cuts k i u [] := by
  simp [word, deriv]

theorem deriv_kills_comm (i : X) : comm k X ≤ LinearMap.ker (deriv k i) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u, v, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, deriv_word, deriv_word,
    cuts_rotate i u v, sub_self]

def cyclicDeriv (k : Type*) [Field k] (i : X) : Cyc k X →ₗ[k] Poly k X :=
  (comm k X).liftQ (deriv k i) (deriv_kills_comm i)

@[simp] theorem cyclicDeriv_trace (i : X) (p : Poly k X) :
    cyclicDeriv k i (trace k X p) = deriv k i p := rfl

/-- Weight accounting includes all multiplicities of repeated arrows. -/
theorem cuts_weight (w : X → ℕ) (i : X) (u a : List X) (d : ℕ)
    (h : wt w u + wt w a = d) :
    cuts k i u a ∈ homogeneous k w (d - w i) ∧ (d < w i → cuts k i u a = 0) := by
  induction u generalizing a with
  | nil => exact ⟨(homogeneous k w _).zero_mem, fun _ => rfl⟩
  | cons x u ih =>
    simp only [wt] at h
    obtain ⟨hm, hz⟩ := ih (a ++ [x]) (by simp [wt]; omega)
    rw [cuts]
    by_cases he : i = x
    · subst x
      rw [if_pos rfl]
      exact ⟨(homogeneous k w _).add_mem (word_mem w _ (by rw [wt_append]; omega)) hm,
        fun _ => by omega⟩
    · rw [if_neg he, zero_add]
      exact ⟨hm, hz⟩

theorem deriv_weight (w : X → ℕ) (i : X) {d : ℕ} {p : Poly k X}
    (h : p ∈ homogeneous k w d) :
    deriv k i p ∈ homogeneous k w (d - w i) ∧ (d < w i → deriv k i p = 0) := by
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨u, hu, rfl⟩ := hp
    rw [deriv_word]
    exact cuts_weight w i u [] d (by simpa [wt] using hu)
  | zero => simp
  | add p q _ _ hp hq =>
    rw [map_add]
    exact ⟨(homogeneous k w _).add_mem hp.1 hq.1, fun hd => by rw [hp.2 hd, hq.2 hd, add_zero]⟩
  | smul a p _ hp =>
    rw [map_smul]
    exact ⟨(homogeneous k w _).smul_mem a hp.1, fun hd => by rw [hp.2 hd, smul_zero]⟩

variable [Fintype X]

/-- All occurrences are counted, and the trace restores their original cyclic word. -/
theorem euler_cuts (w : X → ℕ) (u a : List X) :
    (∑ i, (w i : k) • trace k X (pre k i (cuts k i u a))) =
      (wt w u : k) • trace k X (word k (u ++ a)) := by
  induction u generalizing a with
  | nil => simp [wt, cuts]
  | cons x u ih =>
    simp only [cuts, map_add, smul_add, Finset.sum_add_distrib, ih]
    have hr : trace k X (word k (u ++ (a ++ [x]))) =
        trace k X (word k (x :: (u ++ a))) := by
      rw [← List.append_assoc]
      exact rotate (u ++ a) [x]
    rw [hr, wt, Nat.cast_add, add_smul, List.cons_append]
    congr 1
    rw [Finset.sum_eq_single x]
    · simp
    · intro i _ hix
      simp [hix]
    · simp

theorem euler_piece (w : X → ℕ) {d : ℕ} {p : Poly k X}
    (h : p ∈ homogeneous k w d) :
    (∑ i, (w i : k) • trace k X (pre k i (deriv k i p))) =
      (d : k) • trace k X p := by
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨u, hu, rfl⟩ := hp
    simpa [hu] using euler_cuts (k := k) w u []
  | zero => simp
  | add p q _ _ hp hq =>
    simp only [map_add, smul_add, Finset.sum_add_distrib, hp, hq]
  | smul a p _ hp =>
    simp only [map_smul]
    simp_rw [smul_comm _ a, ← Finset.smul_sum, hp]

#print axioms deriv_kills_comm
#print axioms deriv_weight
#print axioms euler_piece

end HigherReconstruction.Moser

