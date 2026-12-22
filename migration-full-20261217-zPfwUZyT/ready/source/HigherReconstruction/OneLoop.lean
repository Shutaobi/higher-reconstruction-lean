import HigherReconstruction.OneLoopPresentation

/-!
# Corollary 7.6, the power-series line

The proof has a small variation from the paper. Instead of invoking an
Artinian quotient test, we divide in the source by its unique letter
and cancel its nonzero image in k[[y]]. Iterating kills every coefficient
in the kernel, hence kills all cyclic derivatives. The cyclic Euler
identity in characteristic zero then kills the potential.
-/

noncomputable section
namespace HigherReconstruction.Moser.OneLoop

variable {k X : Type*} [Field k] {i : X}

theorem divide_word (hi : ∀ j, j = i) {n : ℕ} {p : Poly k X}
    (hp : p ∈ homogeneous k (len X) (n+1)) :
    ∃ q ∈ homogeneous k (len X) n, p = pre k i q := by
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, hu, rfl⟩ := h
    cases u with
    | nil => simp at hu
    | cons j u =>
      rw [wt_len, List.length_cons, Nat.succ.injEq] at hu
      exact ⟨word k u, word_mem _ _ (by rw [wt_len, hu]), by rw [pre_word, hi j]⟩
  | zero => exact ⟨0, (homogeneous k _ _).zero_mem, (map_zero _).symm⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨p, hp, rfl⟩ := h₁
    obtain ⟨q, hq, rfl⟩ := h₂
    exact ⟨p + q, (homogeneous k _ _).add_mem hp hq, (map_add _ _ _).symm⟩
  | smul a _ _ h =>
    obtain ⟨p, hp, rfl⟩ := h
    exact ⟨a • p, (homogeneous k _ _).smul_mem a hp, (map_smul _ _ _).symm⟩

theorem divide_series (hi : ∀ j, j = i) {P : Series k X} (hp : Valid P) (h₀ : P 0 = 0) :
    ∃ Q, Valid Q ∧ P = times (arrow k i) Q := by
  have h (n : ℕ) := divide_word hi (hp (n+1))
  choose Q hQ hP using h
  refine ⟨Q, hQ, ?_⟩
  have e : times (arrow k i) Q = arrowTimes (len X) i Q :=
    times_arrow (w := len X) i Q
  rw [e]
  funext d
  cases d with
  | zero => simpa [arrowTimes, len] using h₀
  | succ d => simpa [arrowTimes, len] using hP d

theorem equal_words (hi : ∀ j, j = i) (u v : List X) (h : u.length = v.length) :
    u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons x u ih =>
    cases v with
    | nil => simp at h
    | cons y v =>
      rw [List.length_cons, List.length_cons, Nat.succ.injEq] at h
      rw [ih v h, hi x, hi y]

theorem trace_faithful (hi : ∀ j, j = i) {p : Poly k X} (hp : trace k X p = 0) :
    p = 0 := by
  have hm := (Submodule.Quotient.mk_eq_zero (comm k X)).mp hp
  clear hp
  induction hm using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, v, rfl⟩ := h
    rw [equal_words hi (u ++ v) (v ++ u) (by simp [add_comm]), sub_self]
  | zero => rfl
  | add _ _ _ _ h₁ h₂ => rw [h₁, h₂, add_zero]
  | smul _ _ _ h => rw [h, smul_zero]

namespace Presentation
variable [Fintype X] [DecidableEq X] {W : Series k X} (A : Presentation W)

theorem kernel_piece (hw : Valid W) (hm : Minimal W) (n : ℕ)
    {P : Series k X} (hp : Valid P) (he : A.q P = 0) : P n = 0 := by
  obtain ⟨x, hx⟩ := A.one_arrow hw hm
  induction n generalizing P with
  | zero => rw [A.aug hw hm hp, he, Pi.zero_apply, zero_smul]
  | succ n ih =>
    have h₀ : P 0 = 0 := (jac_le_second hw hm ((A.kernel hp).mp he)).2.1
    obtain ⟨Q, hq, ep⟩ := divide_series hx hp h₀
    rw [ep, A.mul (valid_arrow x) hq] at he
    have hz := ih hq (cancel_series (A.arrow_nonzero hw hm x) he)
    have e : times (arrow k x) Q = arrowTimes (len X) x Q :=
      times_arrow (w := len X) x Q
    rw [ep, e]
    simp [arrowTimes, len, hz]

include A in
theorem jac_zero (hw : Valid W) (hm : Minimal W) : jac (len X) W = ⊥ := by
  apply eq_bot_iff.mpr
  intro P hp
  have hg := (jac_closed _ _).graded P hp
  exact (Submodule.mem_bot k).mpr (funext fun n => A.kernel_piece hw hm n hg ((A.kernel hg).mpr hp))

include A in
theorem derivative_zero (hw : Valid W) (hm : Minimal W) (x : X) :
    dCyc (len X) x W = 0 := by
  have h := jac_contains hw x
  rw [A.jac_zero hw hm, Submodule.mem_bot] at h
  exact h

include A in
/-- In characteristic zero the absence of a constant term and of all
cyclic derivatives suffices. There is a unique loop, so cyclic equality
is equality even before quotienting. -/
theorem unique_minimal [CharZero k] (hw : Valid W) (hm : Minimal W) :
    (∃ x : X, ∀ z, z = x) ∧ W = 0 := by
  obtain ⟨x, hx⟩ := A.one_arrow hw hm
  refine ⟨⟨x, hx⟩, ?_⟩
  funext n
  apply trace_faithful hx
  cases n with
  | zero => exact hm 0 (by decide)
  | succ n =>
    have hd (z : X) : deriv k z (W (n+1)) = 0 :=
      congrFun (A.derivative_zero hw hm z) n
    have h := euler_piece (len X) (hw (n+1))
    simp only [hd, map_zero, smul_zero, Finset.sum_const_zero] at h
    have hne : ((n+1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have h' := congrArg (fun p : Cyc k X => ((n+1 : ℕ) : k)⁻¹ • p) h.symm
    simpa only [← mul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] using h'

end Presentation

#print axioms divide_series
#print axioms trace_faithful
#print axioms Presentation.jac_zero
#print axioms Presentation.derivative_zero
#print axioms Presentation.unique_minimal


end HigherReconstruction.Moser.OneLoop
