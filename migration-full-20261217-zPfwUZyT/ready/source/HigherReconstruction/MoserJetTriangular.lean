import HigherReconstruction.MoserJetEndomorphism
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Actual triangular inversion on truncated words

If two augmented generator substitutions agree to degree one, their
difference raises length. In particular if one is the identity, the
other is 1 plus a nilpotent linear operator on the very same jet vector
space. This yields an inverse (finite geometric series), not just a
count of matrix parameters.
-/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open Finset
variable {k X : Type*} [Field k]

private theorem times_sub_left (p q r : Series k X) :
    times (p-q) r = times p r - times q r := by
  funext d
  simp only [times, Pi.sub_apply, map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib]

private theorem times_sub_right (p q r : Series k X) :
    times p (q-r) = times p q - times p r := by
  funext d
  simp only [times, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]

theorem lower_add {n : ℕ} {P Q : Series k X} (hP : LowerBound n P) (hQ : LowerBound n Q) :
    LowerBound n (P+Q) := by
  intro d hd
  rw [Pi.add_apply, hP d hd, hQ d hd, add_zero]

theorem evalWord_rises {A B : X → WordSeries k X} (hA : Augmented A) (hB : Augmented B)
    (h₂ : ∀ x, LowerBound 2 ((A x).val - (B x).val)) (u : List X) :
    LowerBound (u.length+1) ((evalWord A u).val - (evalWord B u).val) := by
  induction u with
  | nil => exact fun _ _ => sub_self _
  | cons x u ih =>
    change LowerBound (u.length+1+1)
      (times (A x).val (evalWord A u).val - times (B x).val (evalWord B u).val)
    have hb : LowerBound 1 (B x).val := fun d hd => by
      have e : d = 0 := by omega
      rw [e, hB x]
    have e :
        times (A x).val (evalWord A u).val - times (B x).val (evalWord B u).val =
        times ((A x).val - (B x).val) (evalWord A u).val +
          times (B x).val ((evalWord A u).val - (evalWord B u).val) := by
      rw [times_sub_left, times_sub_right, sub_add_sub_cancel]
    rw [e]
    refine lower_add ?_ ?_
    · simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using
        lower_mul (h₂ x) (evalWord_bound hA u)
    · simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using lower_mul hb ih

theorem evalPoly_difference (A B : X → WordSeries k X) :
    evalPoly A - evalPoly B =
      Finsupp.linearCombination k (fun u => (evalWord A u).val - (evalWord B u).val) := by
  apply LinearMap.ext
  intro p
  induction p using word_ind with
  | one u =>
    calc
      (evalPoly A - evalPoly B) (word k u) =
          (evalWord A u).val - (evalWord B u).val := by
        rw [LinearMap.sub_apply, evalPoly_word, evalPoly_word]
      _ = _ := by simp [word]
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | smul a p hp => rw [map_smul, map_smul, hp]

theorem evalPoly_rises {A B : X → WordSeries k X} (hA : Augmented A) (hB : Augmented B)
    (h₂ : ∀ x, LowerBound 2 ((A x).val - (B x).val)) {p : Poly k X} {m : ℕ}
    (hp : ∀ u : List X, u.length < m → p u = 0) :
    LowerBound (m+1) (evalPoly A p - evalPoly B p) := by
  intro d hd
  rw [← LinearMap.sub_apply, evalPoly_difference, Finsupp.linearCombination_apply,
    Finsupp.sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro u hu
  have h : m ≤ u.length := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hu) (hp _ (by omega))
  have e := evalWord_rises hA hB h₂ u d (by omega)
  simp only [Pi.smul_apply, Pi.sub_apply] at e ⊢
  rw [e, smul_zero]

/-- Use the genuine module of homogeneous tuples; its subtype is
definitionally the word jet space already constructed. -/
def wordJetModule (k X : Type*) [Field k] (n : ℕ) : Submodule k (Jet k X n) where
  carrier := {J | Good (fun _ : X => 1) J}
  zero_mem' := fun _ => (homogeneous k _ _).zero_mem
  add_mem' hP hQ d := (homogeneous k _ _).add_mem (hP d) (hQ d)
  smul_mem' a _ hP d := (homogeneous k _ _).smul_mem a (hP d)

abbrev JetVec (k X : Type*) [Field k] (n : ℕ) := ↥(wordJetModule k X n)

def JetEndo.linear {n : ℕ} (F : JetEndo k X n) : Module.End k (JetVec k X n) where
  toFun := F.run
  map_add' := F.add
  map_smul' := F.smul

def JetLower {n : ℕ} (m : ℕ) (P : JetVec k X n) : Prop :=
  ∀ d : Fin n, d.val < m → P.val d = 0

theorem flatten_lower {n m : ℕ} {P : JetVec k X n} (h : JetLower m P) :
    ∀ u : List X, u.length < m → flatten P u = 0 := by
  intro u hu
  rw [flatten, Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases e : u.length = i.val
  · rw [show P.val i = 0 from h i (e ▸ hu)]
    rfl
  · exact homogeneous_support (P.property i) (by rwa [unitWeight])

theorem trunc_lower {n : ℕ} {P Q : WordSeries k X} (e : trunc n P = trunc n Q) :
    LowerBound n (P.val - Q.val) := by
  intro d hd
  exact sub_eq_zero.mpr (congrArg (fun J : WordJet k X n => J.val ⟨d,hd⟩) e)

theorem letter_aug : Augmented (letter k (X := X)) := by
  intro x
  change put 1 (word k [x]) 0 = 0
  rw [put_at, if_neg (by decide)]

theorem triangular_raises {n m : ℕ} {A : X → WordJet k X n} (hA : JetAug A)
    (h₂ : ∀ x, LowerBound 2 ((padJet (A x)).val - (letter k x).val))
    {P : JetVec k X n} (hP : JetLower m P) :
    JetLower (m+1) (((JetEndo.ofAssign hA).linear - 1) P) := by
  intro d hd
  have e : evalPoly (letter k) (flatten P) d.val = P.val d :=
    congrArg (fun J : WordJet k X n => J.val d) (polyJet_flat P)
  change evalPoly (fun x => padJet (A x)) (flatten P) d.val - P.val d = 0
  rw [← e]
  exact evalPoly_rises hA letter_aug h₂ (flatten_lower hP) d.val hd

/-- A proof of nilpotence in the endomorphism ring, using exactly the
number of retained lengths; works even for an infinite alphabet. -/
theorem triangular_nilpotent {n : ℕ} (D : Module.End k (JetVec k X n))
    (raises : ∀ m {P}, JetLower m P → JetLower (m+1) (D P)) : D^n = 0 := by
  have aux (m : ℕ) (P : JetVec k X n) : JetLower m ((D^m) P) := by
    induction m with
    | zero => exact fun d hd => (Nat.not_lt_zero _ hd).elim
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact raises m ih
  apply LinearMap.ext
  intro P
  apply Subtype.ext
  funext d
  exact aux n P d d.isLt

theorem bijective_of_identity_linear {n : ℕ} {A : X → WordJet k X n}
    (hA : JetAug A) (h : 2 ≤ n)
    (e : ∀ x, rest h (A x) = trunc 2 (letter k x)) :
    Function.Bijective (subst A) := by
  let f := (JetEndo.ofAssign hA).linear
  have h₂ (x : X) : LowerBound 2 ((padJet (A x)).val - (letter k x).val) := by
    apply trunc_lower
    rw [padJet_cut h, e]
  have hd : IsNilpotent (f - 1) := ⟨n,
    triangular_nilpotent (f - 1) (fun _ _ hp => triangular_raises hA h₂ hp)⟩
  have hu : IsUnit f := by
    have ee : 1 + (f - 1) = f := by
      apply LinearMap.ext
      intro P
      change P + (f P - P) = f P
      rw [add_comm, sub_add_cancel]
    exact ee ▸ IsNilpotent.isUnit_one_add (R := Module.End k (JetVec k X n)) hd
  change Function.Bijective f
  obtain ⟨u, hu⟩ := hu
  rw [← hu]
  let g : Module.End k (JetVec k X n) := ↑(u⁻¹)
  have left : Function.LeftInverse g (u : Module.End k (JetVec k X n)) := by
    intro P
    change (↑(u⁻¹) : Module.End k (JetVec k X n)) ((↑u : Module.End k (JetVec k X n)) P) = P
    rw [← Module.End.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply]
  have right : Function.RightInverse g (u : Module.End k (JetVec k X n)) := by
    intro P
    change (↑u : Module.End k (JetVec k X n)) ((↑(u⁻¹) : Module.End k (JetVec k X n)) P) = P
    rw [← Module.End.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one, Module.End.one_apply]
  exact ⟨left.injective, right.surjective⟩

#print axioms evalWord_rises
#print axioms evalPoly_rises
#print axioms triangular_raises
#print axioms triangular_nilpotent
#print axioms bijective_of_identity_linear

end HigherReconstruction.Moser.InverseLimit

