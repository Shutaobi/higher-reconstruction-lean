import HigherReconstruction.MoserEuler

/-!
# Arrow jets, weight jets, closed commutators

A series is a sequence of finite polynomials, subject to Graded. Its word
coefficient is read at the corresponding weight. The closures below use
literal equality of all coefficients below a cutoff, not an analytic
convergence assumption.
-/

noncomputable section
namespace HigherReconstruction.Moser

variable {k X : Type*} [Field k] {w : X → ℕ}

theorem Graded.sub {P Q : Series k X} (hp : Graded w P) (hq : Graded w Q) :
    Graded w (P - Q) :=
  fun d => (homogeneous k w d).sub_mem (hp d) (hq d)

theorem homogeneous_support {d : ℕ} {p : Poly k X} (hp : p ∈ homogeneous k w d)
    {u : List X} (hne : wt w u ≠ d) : p u = 0 := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨v, hv, rfl⟩ := h
    exact Finsupp.single_eq_of_ne (fun huv => hne (huv ▸ hv))
  | zero => rfl
  | add _ _ _ _ h₁ h₂ => rw [Finsupp.add_apply, h₁, h₂, add_zero]
  | smul a _ _ h => rw [Finsupp.smul_apply, h, smul_zero]

theorem wt_lower (hw : ∀ i, 0 < w i) (u : List X) : u.length ≤ wt w u := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [List.length_cons, wt]
    have := hw x
    omega

theorem wt_upper [Fintype X] (u : List X) :
    wt w u ≤ Finset.univ.sup w * u.length := by
  induction u with
  | nil => simp [wt]
  | cons x u ih =>
    rw [List.length_cons, wt, Nat.mul_succ]
    have : w x ≤ Finset.univ.sup w := Finset.le_sup (Finset.mem_univ x)
    omega

/-- Embed one polynomial into a single weight slot. -/
def put (d : ℕ) (p : Poly k X) : Series k X := Pi.single d p

@[simp] theorem put_at (d n : ℕ) (p : Poly k X) :
    put d p n = if n = d then p else 0 := Pi.single_apply ..

theorem put_graded {p : Poly k X} {d : ℕ} (hp : p ∈ homogeneous k w d) :
    Graded w (put d p) := by
  intro n
  rw [put_at]
  split
  · next e => exact e.symm ▸ hp
  · exact (homogeneous k w n).zero_mem

theorem put_add (d : ℕ) (p q : Poly k X) : put d (p + q) = put d p + put d q := by
  funext n
  by_cases h : n = d <;> simp [h]

theorem put_smul (d : ℕ) (a : k) (p : Poly k X) : put d (a • p) = a • put d p := by
  funext n
  by_cases h : n = d <;> simp [h]

/-- Word-length (<N) jets, i.e. reduction modulo the Nth arrow-ideal power. -/
def ArrowApprox (w : X → ℕ) (I : Submodule k (Series k X)) (P : Series k X) : Prop :=
  ∀ N : ℕ, ∃ Q ∈ I, ∀ u : List X, u.length < N → Q (wt w u) u = P (wt w u) u

def WeightApprox (I : Submodule k (Series k X)) (P : Series k X) : Prop :=
  ∀ N : ℕ, ∃ Q ∈ I, ∀ d < N, Q d = P d

/-- The two cofinality bounds do not require a nonempty alphabet. -/
theorem approx_iff [Fintype X] (hw : ∀ i, 0 < w i)
    {I : Submodule k (Series k X)} (hI : ∀ Q ∈ I, Graded w Q)
    {P : Series k X} (hp : Graded w P) : ArrowApprox w I P ↔ WeightApprox I P := by
  constructor
  · intro h N
    obtain ⟨Q, hq, e⟩ := h N
    refine ⟨Q, hq, fun d hd => Finsupp.ext fun u => ?_⟩
    by_cases hd' : wt w u = d
    · subst d
      exact e u (lt_of_le_of_lt (wt_lower hw u) hd)
    · rw [homogeneous_support (hI Q hq d) hd', homogeneous_support (hp d) hd']
  · intro h N
    obtain ⟨Q, hq, e⟩ := h (Finset.univ.sup w * N + 1)
    refine ⟨Q, hq, fun u hu => ?_⟩
    have bd := (wt_upper (w := w) u).trans (Nat.mul_le_mul_left _ hu.le)
    rw [e (wt w u) (Nat.lt_succ_of_le bd)]

/-- Explicit finite partial sums give approximants; no infinite summation API. -/
theorem approx_of_components {I : Submodule k (Series k X)} {P : Series k X}
    (h : ∀ d, put d (P d) ∈ I) : WeightApprox I P := by
  intro N
  refine ⟨∑ d ∈ Finset.range N, put d (P d), I.sum_mem (fun d _ => h d), ?_⟩
  intro n hn
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
  · simp
  · intro d _ hd
    simp [Ne.symm hd]

/-- The three properties needed of the closed homogeneous Jacobian ideal.
A module suffices: its multiplicative closure is not needed in the argument. -/
structure ClosedHomogeneous (w : X → ℕ) (I : Submodule k (Series k X)) : Prop where
  graded : ∀ P ∈ I, Graded w P
  pieces : ∀ P ∈ I, ∀ d, put d (P d) ∈ I
  closed : ∀ P, Graded w P → ArrowApprox w I P → P ∈ I

theorem ClosedHomogeneous.scale [Fintype X] (hw : ∀ i, 0 < w i)
    {I : Submodule k (Series k X)} (H : ClosedHomogeneous w I)
    {P : Series k X} (hp : P ∈ I) (a : ℕ → k) :
    (fun d => a d • P d) ∈ I := by
  have hg : Graded w (fun d => a d • P d) := fun d =>
    (homogeneous k w d).smul_mem (a d) (H.graded P hp d)
  apply H.closed _ hg
  apply (approx_iff hw H.graded hg).mpr
  apply approx_of_components
  intro d
  rw [put_smul]
  exact I.smul_mem _ (H.pieces P hp d)

/-- The span in the completed space of commutators of two individual words.
Taking the arrow closure is essential. -/
def wordComms (k : Type*) [Field k] (w : X → ℕ) : Submodule k (Series k X) :=
  Submodule.span k {P | ∃ u v, P = put (wt w (u ++ v))
    (word k (u ++ v) - word k (v ++ u))}

theorem wordComms_graded {P : Series k X} (h : P ∈ wordComms k w) : Graded w P := by
  induction h using Submodule.span_induction with
  | mem P hm =>
    obtain ⟨u, v, rfl⟩ := hm
    exact put_graded ((homogeneous k w _).sub_mem (word_mem w _ rfl)
      (word_mem w _ (by rw [wt_append, wt_append, add_comm])))
  | zero => exact fun d => (homogeneous k w d).zero_mem
  | add _ _ _ _ h₁ h₂ => exact fun d => (homogeneous k w d).add_mem (h₁ d) (h₂ d)
  | smul a _ _ h => exact fun d => (homogeneous k w d).smul_mem a (h d)

theorem wordComms_piece {P : Series k X} (h : P ∈ wordComms k w) (d : ℕ) :
    P d ∈ comm k X := by
  induction h using Submodule.span_induction with
  | mem P hm =>
    obtain ⟨u, v, rfl⟩ := hm
    rw [put_at]
    split
    · exact Submodule.subset_span ⟨u, v, rfl⟩
    · exact (comm k X).zero_mem
  | zero => exact (comm k X).zero_mem
  | add _ _ _ _ h₁ h₂ => exact (comm k X).add_mem h₁ h₂
  | smul a _ _ h => exact (comm k X).smul_mem a h

def selectWt (k : Type*) [Field k] (w : X → ℕ) (d : ℕ) : Poly k X →ₗ[k] Poly k X :=
  Finsupp.linearCombination k (fun u => if wt w u = d then word k u else 0)

@[simp] theorem selectWt_word (d : ℕ) (u : List X) :
    selectWt k w d (word k u) = if wt w u = d then word k u else 0 := by
  simp [selectWt, word]

theorem selectWt_id {p : Poly k X} {d : ℕ} (h : p ∈ homogeneous k w d) :
    selectWt k w d p = p := by
  induction h using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨u, hu, rfl⟩ := hm
    simp [hu]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂]
  | smul a _ _ h => rw [map_smul, h]

theorem selectWt_comm {p : Poly k X} (hm : p ∈ comm k X) (d : ℕ) :
    put d (selectWt k w d p) ∈ wordComms k w := by
  induction hm using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, v, rfl⟩ := h
    have e : wt w (v ++ u) = wt w (u ++ v) := by rw [wt_append, wt_append, add_comm]
    rw [map_sub, selectWt_word, selectWt_word, e]
    by_cases he : wt w (u ++ v) = d
    · rw [if_pos he, if_pos he, ← he]
      exact Submodule.subset_span ⟨u, v, rfl⟩
    · rw [if_neg he, if_neg he, sub_self]
      simp [put]
  | zero => simp [put]
  | add _ _ _ _ h₁ h₂ =>
    rw [map_add, put_add]
    exact (wordComms k w).add_mem h₁ h₂
  | smul a _ _ h =>
    rw [map_smul, put_smul]
    exact (wordComms k w).smul_mem a h

/-- Equality of all cyclic pieces is precisely equality modulo the
arrow-closed span of the word commutators. -/
theorem cyclic_iff [Fintype X] (hw : ∀ i, 0 < w i)
    {P Q : Series k X} (hp : Graded w P) (hq : Graded w Q) :
    (∀ d, trace k X (P d) = trace k X (Q d)) ↔
      ArrowApprox w (wordComms k w) (P - Q) := by
  rw [approx_iff hw (fun _ h => wordComms_graded h) (hp.sub hq)]
  constructor
  · intro h
    apply approx_of_components
    intro d
    have hm : (P - Q) d ∈ comm k X := (Submodule.Quotient.eq (comm k X)).mp (h d)
    have e := selectWt_comm (w := w) hm d
    rw [selectWt_id (hp.sub hq d)] at e
    exact e
  · intro h d
    obtain ⟨R, hr, e⟩ := h (d+1)
    apply (Submodule.Quotient.eq (comm k X)).mpr
    change (P - Q) d ∈ comm k X
    rw [← e d (Nat.lt_succ_self d)]
    exact wordComms_piece hr d

#print axioms approx_iff
#print axioms ClosedHomogeneous.scale
#print axioms cyclic_iff

end HigherReconstruction.Moser

