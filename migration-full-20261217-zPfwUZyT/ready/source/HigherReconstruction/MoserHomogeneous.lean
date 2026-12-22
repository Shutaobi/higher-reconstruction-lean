import HigherReconstruction.MoserSeries

/-!
# §7.2. Construct the coefficients bᵢ inside I, before applying the Moser theorem

All formulas are valid for a finite set of loops, including the empty set.
There is no bound on the size of the Jacobi algebra or on the degree of
a representative. We require only a zero constant term, not homogeneity of
either potential. We do not assume that a given algebra isomorphism lifts.
-/

noncomputable section
namespace HigherReconstruction.Moser

variable {k X : Type*} [Field k] {w : X → ℕ}

theorem pre_weight (i : X) {d : ℕ} {p : Poly k X} (h : p ∈ homogeneous k w d) :
    pre k i p ∈ homogeneous k w (w i + d) := by
  induction h using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨u, hu, rfl⟩ := hm
    rw [pre_word]
    exact word_mem w _ (by rw [wt, hu])
  | zero => simp
  | add _ _ _ _ h₁ h₂ =>
    rw [map_add]
    exact (homogeneous k w _).add_mem h₁ h₂
  | smul a _ _ h =>
    rw [map_smul]
    exact (homogeneous k w _).smul_mem a h

def arrowTimes (w : X → ℕ) (i : X) (P : Series k X) : Series k X :=
  fun d => if w i ≤ d then pre k i (P (d - w i)) else 0

theorem arrowTimes_graded (i : X) {P : Series k X} (hp : Graded w P) :
    Graded w (arrowTimes w i P) := by
  intro d
  unfold arrowTimes
  split
  next h =>
    have hm := pre_weight i (hp (d - w i))
    rw [Nat.add_sub_of_le h] at hm
    exact hm
  next => exact (homogeneous k w d).zero_mem

variable [DecidableEq X]

/-- An output weight n in ∂ᵢ comes from the unique input weight n + wᵢ. -/
def dCyc (w : X → ℕ) (i : X) (P : Series k X) : Series k X :=
  fun n => deriv k i (P (n + w i))

theorem dCyc_graded (i : X) {P : Series k X} (hp : Graded w P) :
    Graded w (dCyc w i P) := by
  intro n
  have hm := (deriv_weight w i (hp (n + w i))).1
  rw [Nat.add_sub_cancel] at hm
  exact hm

theorem dCyc_sub (i : X) (P Q : Series k X) :
    dCyc w i (P - Q) = dCyc w i P - dCyc w i Q := by
  funext n
  simp [dCyc]

/-- This is bᵢ, indexed by its output degree, not the degree of the input. -/
def eulerCoeff (w : X → ℕ) (P : Series k X) (i : X) : Series k X :=
  fun n => ((w i : k) / ((n + w i : ℕ) : k)) • dCyc w i P n

theorem coeff_graded (i : X) {P : Series k X} (hp : Graded w P) :
    Graded w (eulerCoeff w P i) :=
  fun n => (homogeneous k w n).smul_mem _ (dCyc_graded i hp n)

theorem coeff_piece (i : X) {P : Series k X} (hp : Graded w P) (d : ℕ) :
    arrowTimes w i (eulerCoeff w P i) d =
      ((w i : k) / (d : k)) • pre k i (deriv k i (P d)) := by
  unfold arrowTimes
  split
  next h => simp only [eulerCoeff, dCyc, Nat.sub_add_cancel h, map_smul]
  next h => rw [(deriv_weight w i (hp d)).2 (Nat.lt_of_not_le h), map_zero, smul_zero]

variable [Fintype X]

theorem dCyc_congr (hw : ∀ i, 0 < w i) {P Q : Series k X}
    (hp : Graded w P) (hq : Graded w Q) (h : ArrowApprox w (wordComms k w) (P - Q))
    (i : X) : dCyc w i P = dCyc w i Q := by
  funext n
  exact congrArg (cyclicDeriv k i) ((cyclic_iff hw hp hq).mpr h (n + w i))

theorem coeff_mem (hw : ∀ i, 0 < w i)
    {I : Submodule k (Series k X)} (H : ClosedHomogeneous w I)
    {P : Series k X} (h : ∀ i, dCyc w i P ∈ I) (i : X) : eulerCoeff w P i ∈ I :=
  H.scale hw (h i) (fun n => (w i : k) / ((n + w i : ℕ) : k))

omit [DecidableEq X] in
theorem sum_graded {b : X → Series k X} (hb : ∀ i, Graded w (b i)) :
    Graded w (∑ i, arrowTimes w i (b i)) := by
  intro d
  rw [Finset.sum_apply]
  exact (homogeneous k w d).sum_mem fun i _ => arrowTimes_graded i (hb i) d

/-- A finite sum of actual products xᵢ bᵢ in the completed space, with
equality to P modulo the arrow-closed commutators. No closure of nI is used. -/
def InArrowImage (w : X → ℕ) (I : Submodule k (Series k X)) (P : Series k X) : Prop :=
  ∃ b : X → Series k X, (∀ i, b i ∈ I) ∧
    ArrowApprox w (wordComms k w) (P - ∑ i, arrowTimes w i (b i))

variable [CharZero k]

theorem euler_formula {P : Series k X} (hp : Graded w P) (h₀ : trace k X (P 0) = 0)
    (d : ℕ) :
    trace k X (P d) = trace k X ((∑ i, arrowTimes w i (eulerCoeff w P i)) d) := by
  rw [Finset.sum_apply, map_sum]
  simp_rw [coeff_piece _ hp, map_smul, div_eq_inv_mul, mul_smul, ← Finset.smul_sum,
    euler_piece w (hp d)]
  by_cases hd : d = 0
  · subst d
    simp [h₀]
  · rw [← mul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd), one_smul]

theorem euler_membership (hw : ∀ i, 0 < w i)
    {I : Submodule k (Series k X)} (H : ClosedHomogeneous w I)
    {P : Series k X} (hp : Graded w P) (h₀ : trace k X (P 0) = 0)
    (h : ∀ i, dCyc w i P ∈ I) : InArrowImage w I P := by
  refine ⟨eulerCoeff w P, coeff_mem hw H h, ?_⟩
  exact (cyclic_iff hw hp (sum_graded (fun i => coeff_graded i hp))).mp (euler_formula hp h₀)

/-- Corollary 7.3, the entire velocity step: from inclusion of both sets
of cyclic derivatives in a closed homogeneous subspace obtain the
hypothesis Δ ∈ π(n I) of the equal-ideal criterion. The two series need
neither be homogeneous nor have finite-dimensional Jacobi algebra. -/
theorem velocity (hw : ∀ i, 0 < w i)
    {I : Submodule k (Series k X)} (H : ClosedHomogeneous w I)
    {V W : Series k X} (hv : Graded w V) (hw' : Graded w W)
    (h₀ : trace k X (V 0) = trace k X (W 0))
    (hV : ∀ i, dCyc w i V ∈ I) (hW : ∀ i, dCyc w i W ∈ I) :
    InArrowImage w I (V - W) := by
  apply euler_membership hw H (hv.sub hw')
  · rw [Pi.sub_apply, map_sub, h₀, sub_self]
  · intro i
    rw [dCyc_sub]
    exact I.sub_mem (hV i) (hW i)

#print axioms dCyc_congr
#print axioms coeff_mem
#print axioms euler_formula
#print axioms euler_membership
#print axioms velocity

end HigherReconstruction.Moser

