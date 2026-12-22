import HigherReconstruction.OneLoopSeries

/-!
# §7.6. Minimal presentations of the power-series line

At this stage X is an arbitrary finite set of arrows, not a singleton.
Reduction modulo the second arrow power is proved directly from
minimality of the cyclic class and the definition of the Jacobian ideal.
-/

noncomputable section
namespace HigherReconstruction.Moser.OneLoop

open Finset
variable {k X : Type*} [Field k]

def len (X : Type*) : X → ℕ := fun _ => 1

@[simp] theorem wt_len (u : List X) : wt (len X) u = u.length := by
  induction u with
  | nil => rfl
  | cons x u ih => rw [wt, ih, List.length_cons, Nat.add_comm]; rfl

abbrev Valid (P : Series k X) := Graded (len X) P

def empty (k X : Type*) [Field k] : Series k X := put 0 (word k [])
def arrow (k : Type*) [Field k] (i : X) : Series k X := put 1 (word k [i])

theorem valid_empty : Valid (empty k X) := put_graded (word_mem _ _ rfl)

theorem valid_arrow (i : X) : Valid (arrow k i) := put_graded (word_mem _ _ rfl)

theorem valid_add {P Q : Series k X} (hp : Valid P) (hq : Valid Q) : Valid (P + Q) :=
  fun d => (homogeneous k (len X) d).add_mem (hp d) (hq d)

theorem valid_smul (a : k) {P : Series k X} (hp : Valid P) : Valid (a • P) :=
  fun d => (homogeneous k (len X) d).smul_mem a (hp d)

theorem valid_zero : Valid (0 : Series k X) := fun d => (homogeneous k (len X) d).zero_mem

@[simp] theorem cat_empty_left (p : Poly k X) : cat k X (word k []) p = p := by
  induction p using word_ind with
  | one u => rw [cat_word]; rfl
  | zero => simp
  | add _ _ hp hq => rw [map_add, hp, hq]
  | smul _ _ hp => rw [map_smul, hp]

@[simp] theorem cat_empty_right (p : Poly k X) : cat k X p (word k []) = p := by
  induction p using word_ind with
  | one u => rw [cat_word, List.append_nil]
  | zero => simp
  | add _ _ hp hq => rw [map_add, LinearMap.add_apply, hp, hq]
  | smul _ _ hp => rw [map_smul, LinearMap.smul_apply, hp]

theorem const_poly {P : Series k X} (hp : Valid P) :
    P 0 = (P 0 []) • word k [] := by
  apply Finsupp.ext
  intro u
  cases u with
  | nil => simp [word]
  | cons x u =>
    rw [homogeneous_support (hp 0) (by simp)]
    simp [word]

@[simp] theorem times_zero (P Q : Series k X) :
    times P Q 0 = cat k X (P 0) (Q 0) := by simp [times]

theorem times_one (P Q : Series k X) : times P Q 1 =
    cat k X (P 0) (Q 1) + cat k X (P 1) (Q 0) := by
  unfold times
  rw [Finset.Nat.sum_antidiagonal_succ]
  simp

/-- The closed two-sided ideal of series whose constant and linear terms vanish. -/
def second (k X : Type*) [Field k] : Submodule k (Series k X) where
  carrier := {P | Valid P ∧ P 0 = 0 ∧ P 1 = 0}
  zero_mem' := ⟨valid_zero, rfl, rfl⟩
  add_mem' := by
    rintro P Q ⟨hp, hp₀, hp₁⟩ ⟨hq, hq₀, hq₁⟩
    exact ⟨valid_add hp hq, by simp [hp₀, hq₀], by simp [hp₁, hq₁]⟩
  smul_mem' := by
    rintro a P ⟨hp, hp₀, hp₁⟩
    exact ⟨valid_smul a hp, by simp [hp₀], by simp [hp₁]⟩

theorem second_closed [Fintype X] : ClosedIdeal (len X) (second k X) where
  graded := fun _ h => h.1
  left := by
    rintro P Q hp ⟨hq, hq₀, hq₁⟩
    exact ⟨hp.times hq, by simp [hq₀], by simp [times_one, hq₀, hq₁]⟩
  right := by
    rintro P Q ⟨hp, hp₀, hp₁⟩ hq
    exact ⟨hp.times hq, by simp [hp₀], by simp [times_one, hp₀, hp₁]⟩
  closed := by
    intro P hp h
    have hs : ∀ Q ∈ second k X, Valid Q := fun _ hq => hq.1
    obtain ⟨Q, ⟨_, hq₀, hq₁⟩, e⟩ := (approx_iff (w := len X) (fun _ => Nat.zero_lt_one)
      hs hp).mp h 2
    exact ⟨hp, (e 0 (by decide)).symm.trans hq₀, (e 1 (by decide)).symm.trans hq₁⟩

/-- Minimality is imposed on the cyclic class, including weight 0. -/
def Minimal (W : Series k X) : Prop := ∀ n < 3, trace k X (W n) = 0

variable [Fintype X] [DecidableEq X] {W : Series k X}

theorem jac_le_second (hw : Valid W) (hmin : Minimal W) :
    jac (len X) W ≤ second k X := by
  apply jac_le second_closed
  intro i
  have h (n : ℕ) (hn : n < 2) : dCyc (len X) i W n = 0 := by
    change deriv k i (W (n+1)) = 0
    rw [← cyclicDeriv_trace, hmin (n+1) (by omega), map_zero]
  exact ⟨dCyc_graded i hw, h 0 (by decide), h 1 (by decide)⟩

/-- A unital, surjective ordinary k-algebra map from the completed
free algebra onto k[[y]], with kernel J(W). Its values on nongraded
sequences are irrelevant. There is no continuity or linear-part field. -/
structure Presentation (W : Series k X) where
  q : Series k X → ℕ → k
  one : q (empty k X) = unit k
  add : ∀ {P Q}, Valid P → Valid Q → q (P + Q) = q P + q Q
  smul : ∀ (a : k) {P}, Valid P → q (a • P) = a • q P
  mul : ∀ {P Q}, Valid P → Valid Q → q (times P Q) = prod (q P) (q Q)
  onto : ∀ f : ℕ → k, ∃ P, Valid P ∧ q P = f
  kernel : ∀ {P}, Valid P → (q P = 0 ↔ P ∈ jac (len X) W)

namespace Presentation
variable (A : Presentation W)

omit [Fintype X] in
theorem sub {P Q : Series k X} (hp : Valid P) (hq : Valid Q) :
    A.q (P - Q) = A.q P - A.q Q := by
  rw [sub_eq_add_neg, ← neg_one_smul k Q, A.add hp (valid_smul _ hq), A.smul _ hq,
    neg_one_smul, sub_eq_add_neg]

theorem jets (hw : Valid W) (hmin : Minimal W)
    {P Q : Series k X} (hp : Valid P) (hq : Valid Q) (e : A.q P = A.q Q) :
    P 0 = Q 0 ∧ P 1 = Q 1 := by
  have h : P - Q ∈ jac (len X) W := (A.kernel (hp.sub hq)).mp
    (by rw [A.sub hp hq, e, sub_self])
  have hl := jac_le_second hw hmin h
  exact ⟨sub_eq_zero.mp hl.2.1, sub_eq_zero.mp hl.2.2⟩

end Presentation

#print axioms second_closed
#print axioms jac_le_second
#print axioms Presentation.jets


namespace Presentation
variable (A : Presentation W)

theorem lift_zero (hw : Valid W) (hm : Minimal W)
    {L : Series k X} (hL : Valid L) (hY : A.q L = Y k) : L 0 = 0 := by
  have zero : L 0 [] = 0 := by
    by_contra hne
    let a := (L 0 [])⁻¹
    obtain ⟨G, hg, eg⟩ := A.onto (fun n => a ^ n)
    have ht := (valid_empty (k := k) (X := X)).sub (valid_smul a hL)
    have hq : A.q (times (empty k X - a • L) G) = A.q (empty k X) := by
      rw [A.mul ht hg, A.sub valid_empty (valid_smul _ hL), A.smul _ hL,
        A.one, hY, eg, geometric]
    have e := (A.jets hw hm (ht.times hg) valid_empty hq).1
    have hc : (empty k X - a • L) 0 = 0 := by
      rw [Pi.sub_apply, Pi.smul_apply, const_poly hL, ← mul_smul,
        show a * L 0 [] = 1 from inv_mul_cancel₀ hne, one_smul]
      simp [empty]
    rw [times_zero, hc, map_zero, LinearMap.zero_apply] at e
    have bad := congrArg (fun p : Poly k X => p []) e
    simp [empty, word] at bad
  rw [const_poly hL, zero, zero_smul]

theorem low (hw : Valid W) (hm : Minimal W) {L : Series k X}
    (hL : Valid L) (hY : A.q L = Y k) {P G : Series k X}
    (hp : Valid P) (hg : Valid G) (eg : A.q G = tail (A.q P)) :
    P 0 = (A.q P 0) • word k [] ∧ P 1 = cat k X (L 1) (G 0) := by
  have hc := valid_smul (A.q P 0) (valid_empty (k := k) (X := X))
  have e : A.q P = A.q ((A.q P 0) • empty k X + times L G) := by
    rw [A.add hc (hL.times hg), A.smul _ valid_empty, A.one, A.mul hL hg, eg, hY]
    exact split_tail (A.q P)
  have jets := A.jets hw hm hp (valid_add hc (hL.times hg)) e
  simpa [times_one, A.lift_zero hw hm hL hY, empty] using jets

/-- In particular augmentation compatibility is forced, not supplied. -/
theorem aug (hw : Valid W) (hm : Minimal W) {P : Series k X} (hp : Valid P) :
    P 0 = (A.q P 0) • word k [] := by
  obtain ⟨L, hL, hY⟩ := A.onto (Y k)
  obtain ⟨G, hg, eg⟩ := A.onto (tail (A.q P))
  exact (A.low hw hm hL hY hp hg eg).1

/-- A lift L of y spans the entire cotangent space. -/
theorem linear_part (hw : Valid W) (hm : Minimal W)
    {L : Series k X} (hL : Valid L) (hY : A.q L = Y k)
    {P : Series k X} (hp : Valid P) :
    P 1 = (A.q P 1) • L 1 := by
  obtain ⟨G, hg, eg⟩ := A.onto (tail (A.q P))
  rw [(A.low hw hm hL hY hp hg eg).2, A.aug hw hm hg, eg, map_smul, cat_empty_right]
  rfl

theorem arrow_linear (hw : Valid W) (hm : Minimal W)
    {L : Series k X} (hL : Valid L) (hY : A.q L = Y k) (i : X) :
    word k [i] = (A.q (arrow k i) 1) • L 1 := by
  simpa only [arrow, put_at, if_true] using A.linear_part hw hm hL hY (valid_arrow i)

include A in
theorem one_arrow (hw : Valid W) (hm : Minimal W) : ∃ i : X, ∀ j, j = i := by
  obtain ⟨L, hL, hY⟩ := A.onto (Y k)
  have ne : Nonempty X := by
    by_contra hn
    have he : L = 0 := by
      funext n
      apply Finsupp.ext
      intro u
      cases u with
      | nil =>
        by_cases h : n = 0
        · subst n
          rw [A.lift_zero hw hm hL hY]
          rfl
        · exact homogeneous_support (hL n) (by simp [Ne.symm h])
      | cons i _ => exact (hn ⟨i⟩).elim
    rw [he, (A.kernel valid_zero).mpr (Submodule.zero_mem _)] at hY
    have bad := congrFun hY 1
    simp at bad
  obtain ⟨i⟩ := ne
  refine ⟨i, fun j => ?_⟩
  by_contra eji
  have ei := A.arrow_linear hw hm hL hY i
  have ej := A.arrow_linear hw hm hL hY j
  have hi : A.q (arrow k i) 1 ≠ 0 := by
    intro h
    rw [h, zero_smul] at ei
    exact (Finsupp.single_ne_zero.mpr (one_ne_zero : (1 : k) ≠ 0)) ei
  have e := congrArg (fun p : Poly k X => p [j]) ei
  have hz : L 1 [j] = 0 := by
    change word k [i] [j] = (_ • L 1 : Poly k X) [j] at e
    rw [Finsupp.smul_apply, smul_eq_mul, word,
      Finsupp.single_eq_of_ne (by simp [eji])] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hi
  have e' := congrArg (fun p : Poly k X => p [j]) ej
  simp [word, hz] at e'

theorem arrow_nonzero (hw : Valid W) (hm : Minimal W) (i : X) :
    A.q (arrow k i) ≠ 0 := by
  intro h
  have h₁ := (jac_le_second hw hm ((A.kernel (valid_arrow i)).mp h)).2.2
  have e := congrArg (fun p : Poly k X => p [i]) h₁
  simp [arrow, word] at e

end Presentation

#print axioms Presentation.lift_zero
#print axioms Presentation.aug
#print axioms Presentation.linear_part
#print axioms Presentation.one_arrow

end HigherReconstruction.Moser.OneLoop
