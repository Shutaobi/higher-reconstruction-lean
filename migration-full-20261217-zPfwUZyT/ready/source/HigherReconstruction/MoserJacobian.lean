import HigherReconstruction.MoserProducts

/-!
# The actual Jacobian ideal and the velocity premise of Theorem 7.2

J is the least arrow-closed two-sided ideal containing the cyclic
derivatives. The auxiliary homogeneous core of a closed ideal I consists
of the genuine series all of whose individual weight pieces lie in I.
It is a closed two-sided ideal: this proves, rather than assumes, that a
weighted homogeneous potential has homogeneous J. No finiteness or
isolatedness assumption is used.
-/

noncomputable section
namespace HigherReconstruction.Moser

open Finset
variable {k X : Type*} [Field k] {w : X → ℕ}

/-- All products are the completed (not commutative) convolutions. -/
structure TwoSided (w : X → ℕ) (I : Submodule k (Series k X)) : Prop where
  graded : ∀ Q ∈ I, Graded w Q
  left : ∀ P Q, Graded w P → Q ∈ I → times P Q ∈ I
  right : ∀ P Q, P ∈ I → Graded w Q → times P Q ∈ I

structure ClosedIdeal (w : X → ℕ) (I : Submodule k (Series k X)) : Prop
    extends TwoSided w I where
  closed : ∀ P, Graded w P → ArrowApprox w I P → P ∈ I

def Pieces (I : Submodule k (Series k X)) : Prop :=
  ∀ P ∈ I, ∀ d, put d (P d) ∈ I

theorem ClosedIdeal.homogeneous {I : Submodule k (Series k X)} (h : ClosedIdeal w I)
    (hh : Pieces I) : ClosedHomogeneous w I :=
  ⟨h.graded, hh, h.closed⟩

theorem put_sum {α : Type*} (s : Finset α) (d : ℕ) (p : α → Poly k X) :
    put d (∑ i ∈ s, p i) = ∑ i ∈ s, put d (p i) := by
  funext n
  by_cases e : n = d <;> simp [Finset.sum_apply, e]

theorem times_piece (P Q : Series k X) (d : ℕ) :
    put d (times P Q d) = ∑ ij ∈ antidiagonal d,
      times (put ij.1 (P ij.1)) (put ij.2 (Q ij.2)) := by
  unfold times
  rw [put_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  exact (mem_antidiagonal.mp hij) ▸ (times_put ij.1 ij.2 (P ij.1) (Q ij.2)).symm

def core (w : X → ℕ) (I : Submodule k (Series k X)) : Submodule k (Series k X) where
  carrier := {P | Graded w P ∧ ∀ d, put d (P d) ∈ I}
  zero_mem' := ⟨fun d => (homogeneous k w d).zero_mem, fun d => by simp [put]⟩
  add_mem' := by
    rintro P Q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    refine ⟨fun d => (homogeneous k w d).add_mem (hp d) (hq d), fun d => ?_⟩
    rw [Pi.add_apply, put_add]
    exact I.add_mem (hp' d) (hq' d)
  smul_mem' := by
    rintro a P ⟨hp, hp'⟩
    refine ⟨fun d => (homogeneous k w d).smul_mem a (hp d), fun d => ?_⟩
    rw [Pi.smul_apply, put_smul]
    exact I.smul_mem a (hp' d)

theorem core_ideal [Fintype X] (hw : ∀ i, 0 < w i)
    {I : Submodule k (Series k X)} (hi : TwoSided w I) : ClosedIdeal w (core w I) where
  graded := fun _ h => h.1
  left := by
    rintro P Q hp ⟨hq, hq'⟩
    refine ⟨hp.times hq, fun d => ?_⟩
    rw [times_piece]
    exact I.sum_mem fun ij _ => hi.left _ _ (put_graded (hp ij.1)) (hq' ij.2)
  right := by
    rintro P Q ⟨hp, hp'⟩ hq
    refine ⟨hp.times hq, fun d => ?_⟩
    rw [times_piece]
    exact I.sum_mem fun ij _ => hi.right _ _ (hp' ij.1) (put_graded (hq ij.2))
  closed := by
    intro P hp h
    refine ⟨hp, fun d => ?_⟩
    obtain ⟨Q, hq, e⟩ := (approx_iff hw (fun Q (hQ : Q ∈ core w I) => hQ.1) hp).mp h (d+1)
    rw [← e d (Nat.lt_succ_self d)]
    exact hq.2 d

variable [DecidableEq X]

/-- Defined by intersection of all closed two-sided ideals containing
the cyclic derivatives. The explicit grading clause keeps the ambient
space of arbitrary sequences out of the definition of the ring. -/
def jac (w : X → ℕ) (W : Series k X) : Submodule k (Series k X) where
  carrier := {P | Graded w P ∧ ∀ I : Submodule k (Series k X), ClosedIdeal w I →
    (∀ i, dCyc w i W ∈ I) → P ∈ I}
  zero_mem' := ⟨fun d => (homogeneous k w d).zero_mem, fun I _ _ => I.zero_mem⟩
  add_mem' := by
    rintro P Q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    exact ⟨fun d => (homogeneous k w d).add_mem (hp d) (hq d),
      fun I hI h => I.add_mem (hp' I hI h) (hq' I hI h)⟩
  smul_mem' := by
    rintro a P ⟨hp, hp'⟩
    exact ⟨fun d => (homogeneous k w d).smul_mem a (hp d),
      fun I hI h => I.smul_mem a (hp' I hI h)⟩

theorem jac_le {W : Series k X} {I : Submodule k (Series k X)} (hI : ClosedIdeal w I)
    (h : ∀ i, dCyc w i W ∈ I) : jac w W ≤ I := fun _ hp => hp.2 I hI h

theorem jac_contains {W : Series k X} (hW : Graded w W) (i : X) :
    dCyc w i W ∈ jac w W :=
  ⟨dCyc_graded i hW, fun _ _ h => h i⟩

theorem jac_closed (w : X → ℕ) (W : Series k X) : ClosedIdeal w (jac w W) where
  graded := fun _ h => h.1
  left := by
    rintro P Q hp ⟨hq, hq'⟩
    exact ⟨hp.times hq, fun I hI h => hI.left _ _ hp (hq' I hI h)⟩
  right := by
    rintro P Q ⟨hp, hp'⟩ hq
    exact ⟨hp.times hq, fun I hI h => hI.right _ _ (hp' I hI h) hq⟩
  closed := by
    intro P hp h
    refine ⟨hp, fun I hI hD => hI.closed _ hp ?_⟩
    intro N
    obtain ⟨Q, hq, e⟩ := h N
    exact ⟨Q, jac_le hI hD hq, e⟩

variable [Fintype X]

theorem jac_congr (hw : ∀ i, 0 < w i) {P Q : Series k X}
    (hp : Graded w P) (hq : Graded w Q) (h : ArrowApprox w (allComms k w) (P - Q)) :
    jac w P = jac w Q := by
  have e := dCyc_congr hw hp hq
    ((cyclic_iff hw hp hq).mp ((cyclic_iff_all hw hp hq).mpr h))
  apply le_antisymm
  · exact jac_le (jac_closed w Q) fun i => (e i).symm ▸ jac_contains hq i
  · exact jac_le (jac_closed w P) fun i => e i ▸ jac_contains hp i

/-- Hypothesis on the cyclic class rather than on a special choice
of polynomial representative. -/
def OneWeight (W : Series k X) (m : ℕ) : Prop :=
  ∀ d, d ≠ m → trace k X (W d) = 0

omit [Fintype X] in
theorem derivative_supported {W : Series k X} {m : ℕ} (hm : OneWeight W m)
    (i : X) (n : ℕ) (hn : n + w i ≠ m) : dCyc w i W n = 0 := by
  change deriv k i (W (n + w i)) = 0
  rw [← cyclicDeriv_trace, hm _ hn, map_zero]

theorem jac_pieces (hw : ∀ i, 0 < w i) {W : Series k X} (hW : Graded w W)
    {m : ℕ} (hm : OneWeight W m) : Pieces (jac w W) := by
  suffices h : jac w W ≤ core w (jac w W) from fun _ hp => (h hp).2
  apply jac_le (core_ideal hw (jac_closed w W).toTwoSided)
  intro i
  refine ⟨dCyc_graded i hW, fun d => ?_⟩
  by_cases e : d + w i = m
  · have eq : put d (dCyc w i W d) = dCyc w i W := by
      funext n
      rw [put_at]
      split
      next he => rw [he]
      next he => exact (derivative_supported hm i n (by omega)).symm
    rw [eq]
    exact jac_contains hW i
  · rw [derivative_supported hm i d e]
    simp [put]

variable [CharZero k]

/-- §7.2, lines 2918–2932, with the actual Jacobian, augmentation
product and closed commutators. This is the second hypothesis of
Theorem 7.2; no right equivalence is postulated here. -/
theorem homogeneous_ideal_velocity (hw : ∀ i, 0 < w i)
    {V W : Series k X} (hV : Graded w V) (hW : Graded w W)
    (h₀ : trace k X (V 0) = trace k X (W 0))
    (eq : jac w V = jac w W) (hom : Pieces (jac w W)) :
    PiNI w (jac w W) (V - W) := by
  apply InArrowImage.toPiNI hw
  apply velocity hw ((jac_closed w W).homogeneous hom) hV hW h₀ _ (jac_contains hW)
  rw [← eq]
  exact jac_contains hV

theorem weighted_velocity (hw : ∀ i, 0 < w i)
    {V W : Series k X} (hV : Graded w V) (hW : Graded w W)
    (h₀ : trace k X (V 0) = trace k X (W 0))
    (eq : jac w V = jac w W) {m : ℕ} (hm : OneWeight W m) :
    PiNI w (jac w W) (V - W) :=
  homogeneous_ideal_velocity hw hV hW h₀ eq (jac_pieces hw hW hm)

#print axioms core_ideal
#print axioms jac_closed
#print axioms jac_congr
#print axioms jac_pieces
#print axioms homogeneous_ideal_velocity
#print axioms weighted_velocity

end HigherReconstruction.Moser

