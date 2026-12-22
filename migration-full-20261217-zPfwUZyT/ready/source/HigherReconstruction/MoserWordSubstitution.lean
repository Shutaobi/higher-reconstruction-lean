import HigherReconstruction.MoserJetAlgebra

/-!
# §7.1: actual substitution of finite words, respecting the arrow filtration

Words are evaluated by ordered multiplication of the generator images in
the completed word space. The finite-support extension is a true linear
map. The filtration statement proves that a correction to the source
above a jet cutoff has no effect below that cutoff; this must not be
postulated as continuity.
-/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open Finset

variable {k X : Type*} [Field k]

abbrev WordSeries (k X : Type*) [Field k] := Finished k X (fun _ : X => 1)
abbrev WordJet (k X : Type*) [Field k] (n : ℕ) := Truncated k X (fun _ : X => 1) n

def letter (k : Type*) [Field k] (x : X) : WordSeries k X :=
  ⟨put 1 (word k [x]), put_graded (word_mem _ _ rfl)⟩

def evalWord (A : X → WordSeries k X) : List X → WordSeries k X
  | [] => fUnit
  | x :: u => fMul (A x) (evalWord A u)

@[simp] theorem evalWord_append (A : X → WordSeries k X) (u v : List X) :
    evalWord A (u ++ v) = fMul (evalWord A u) (evalWord A v) := by
  induction u with
  | nil => exact (f_one_mul _).symm
  | cons x u ih =>
    simp only [List.cons_append, evalWord, ih, fMul_assoc]

@[simp] theorem evalWord_letter (A : X → WordSeries k X) (x : X) :
    evalWord A [x] = A x := f_mul_one _

/-- Extension to finite linear combinations of words. The evaluation
still takes values in formal series, so all changes of order must be
bounded in a subsequent cutoff. -/
def evalPoly (A : X → WordSeries k X) : Poly k X →ₗ[k] Series k X :=
  Finsupp.linearCombination k (fun u => (evalWord A u).val)

@[simp] theorem evalPoly_word (A : X → WordSeries k X) (u : List X) :
    evalPoly A (word k u) = (evalWord A u).val := by simp [evalPoly, word]

theorem evalPoly_graded (A : X → WordSeries k X) (P : Poly k X) :
    Graded (fun _ : X => 1) (evalPoly A P) := by
  induction P using word_ind with
  | one u => rw [evalPoly_word]; exact (evalWord A u).property
  | zero =>
    rw [map_zero]
    exact fun d => (homogeneous k (fun _ : X => 1) d).zero_mem
  | add p q hp hq =>
    intro d
    rw [map_add, Pi.add_apply]
    exact (homogeneous k _ _).add_mem (hp d) (hq d)
  | smul a p hp =>
    intro d
    rw [map_smul, Pi.smul_apply]
    exact (homogeneous k _ _).smul_mem a (hp d)

def evalValue (A : X → WordSeries k X) (P : Poly k X) : WordSeries k X :=
  ⟨evalPoly A P, evalPoly_graded A P⟩

@[simp] theorem evalValue_word (A : X → WordSeries k X) (u : List X) :
    evalValue A (word k u) = evalWord A u := Subtype.ext (evalPoly_word A u)

theorem evalValue_add (A : X → WordSeries k X) (p q : Poly k X) :
    evalValue A (p + q) = fAdd (evalValue A p) (evalValue A q) :=
  Subtype.ext (map_add _ _ _)

theorem evalValue_smul (A : X → WordSeries k X) (a : k) (p : Poly k X) :
    evalValue A (a • p) = fScale a (evalValue A p) := Subtype.ext (map_smul _ _ _)

/- Scalar linearity of convolution in the two arguments, before any
cutoff. No commutativity of concatenation is used. -/
private theorem times_ladd (p q r : Series k X) :
    times (p+q) r = times p r + times q r := by
  funext d
  simp only [times, Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]

private theorem times_radd (p q r : Series k X) :
    times p (q+r) = times p q + times p r := by
  funext d
  simp only [times, Pi.add_apply, map_add, Finset.sum_add_distrib]

private theorem times_lsmul (a : k) (p q : Series k X) :
    times (a • p) q = a • times p q := by
  funext d
  simp only [times, Pi.smul_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]

private theorem times_rsmul (a : k) (p q : Series k X) :
    times p (a • q) = a • times p q := by
  funext d
  simp only [times, Pi.smul_apply, map_smul, Finset.smul_sum]

@[simp] private theorem times_zero_left (p : Series k X) : times 0 p = 0 := by
  funext d
  simp [times]

@[simp] private theorem times_zero_right (p : Series k X) : times p 0 = 0 := by
  funext d
  simp [times]

theorem evalPoly_cat (A : X → WordSeries k X) (p q : Poly k X) :
    evalPoly A (cat k X p q) = times (evalPoly A p) (evalPoly A q) := by
  induction p using word_ind with
  | one u =>
    induction q using word_ind with
    | one v =>
      simp only [cat_word, evalPoly_word, evalWord_append]
      rfl
    | zero => simp
    | add p q hp hq => simp only [map_add, times_radd, hp, hq]
    | smul a p hp => simp only [map_smul, times_rsmul, hp]
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, times_ladd, hp, hq]
  | smul a p hp => simp only [map_smul, LinearMap.smul_apply, times_lsmul, hp]

theorem evalValue_cat (A : X → WordSeries k X) (p q : Poly k X) :
    evalValue A (cat k X p q) = fMul (evalValue A p) (evalValue A q) :=
  Subtype.ext (evalPoly_cat A p q)

def LowerBound (n : ℕ) (P : Series k X) : Prop := ∀ d < n, P d = 0

theorem lower_mul {a b : ℕ} {P Q : Series k X} (hP : LowerBound a P) (hQ : LowerBound b Q) :
    LowerBound (a+b) (times P Q) := by
  intro d hd
  apply Finset.sum_eq_zero
  intro ij hin
  have e := Finset.mem_antidiagonal.mp hin
  by_cases h : ij.1 < a
  · simp [hP _ h]
  · have h' : ij.2 < b := by omega
    simp [hQ _ h']

/-- Exactly the augmentation condition on the chosen images. -/
def Augmented (A : X → WordSeries k X) : Prop := ∀ x, (A x).val 0 = 0

theorem evalWord_bound {A : X → WordSeries k X} (hA : Augmented A) (u : List X) :
    LowerBound u.length (evalWord A u).val := by
  induction u with
  | nil => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | cons x u ih =>
    have ha : LowerBound 1 (A x).val := fun d hd => by
      have e : d = 0 := by omega
      simpa [e] using hA x
    simpa [evalWord, fMul, List.length_cons, Nat.add_comm] using lower_mul ha ih

theorem evalPoly_bound {A : X → WordSeries k X} (hA : Augmented A) {P : Poly k X}
    (n : ℕ) (hp : ∀ u : List X, u.length < n → P u = 0) :
    LowerBound n (evalPoly A P) := by
  intro d hd
  rw [evalPoly, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro u hu
  have h : n ≤ u.length := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hu) (hp _ (by omega))
  rw [Pi.smul_apply, evalWord_bound hA u d (lt_of_lt_of_le hd h), smul_zero]

/-- If two finite polynomials differ by terms at or above n, their
evaluations have identical n-jets. -/
theorem evalValue_input_congr {A : X → WordSeries k X} (hA : Augmented A) {p q : Poly k X}
    (n : ℕ) (e : ∀ u : List X, u.length < n → p u = q u) :
    trunc n (evalValue A p) = trunc n (evalValue A q) := by
  apply Subtype.ext
  funext i
  change evalPoly A p i.val = evalPoly A q i.val
  apply sub_eq_zero.mp
  have h := evalPoly_bound hA n (P := p-q) (fun u hu => by rw [Finsupp.sub_apply, e u hu, sub_self])
  simpa only [map_sub, Pi.sub_apply] using h i.val i.isLt

/-- If all images of individual generators agree modulo n, the
evaluated words, and subsequently all polynomial evaluations, agree
there as well. -/
theorem evalWord_assign_congr {A B : X → WordSeries k X} (n : ℕ)
    (e : ∀ x, trunc n (A x) = trunc n (B x)) (u : List X) :
    trunc n (evalWord A u) = trunc n (evalWord B u) := by
  induction u with
  | nil => rfl
  | cons x u ih => simp only [evalWord, trunc_mul, e, ih]

theorem evalValue_assign_congr {A B : X → WordSeries k X} (n : ℕ)
    (e : ∀ x, trunc n (A x) = trunc n (B x)) (p : Poly k X) :
    trunc n (evalValue A p) = trunc n (evalValue B p) := by
  induction p using word_ind with
  | one u => simp only [evalValue_word, evalWord_assign_congr n e]
  | zero =>
    apply Subtype.ext
    funext d
    change evalPoly A 0 d.val = evalPoly B 0 d.val
    rw [map_zero, map_zero]
  | add p q hp hq => simp only [evalValue_add, trunc_add, hp, hq]
  | smul a p hp => simp only [evalValue_smul, trunc_scale, hp]

#print axioms evalPoly_cat
#print axioms evalValue_input_congr
#print axioms evalValue_assign_congr

end HigherReconstruction.Moser.InverseLimit

