import HigherReconstruction.MoserWordSubstitution

/-!
# §7.1: generator substitution on genuine truncated word algebras

A jet is a tuple of homogeneous finite polynomials in degrees <n.
Flattening it gives a polynomial representative. Ordered substitution
on that representative honours the jet relation, is unital, additive,
multiplicative and commutes with truncation.
-/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open Finset
variable {k X : Type*} [Field k]

theorem evalWord_letters (u : List X) :
    evalWord (letter k) u =
      (⟨put u.length (word k u), put_graded (word_mem _ _ (unitWeight u))⟩ :
        WordSeries k X) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [evalWord, ih]
    apply Subtype.ext
    change times (put 1 (word k [x])) (put u.length (word k u)) =
      put (x::u).length (word k (x::u))
    rw [times_put, cat_word]
    simp [Nat.add_comm]

theorem evalPoly_letters (p : Poly k X) (d : ℕ) :
    evalPoly (letter k) p d = selectWt k (fun _ : X => 1) d p := by
  induction p using word_ind with
  | one u =>
    rw [evalPoly_word, evalWord_letters, selectWt_word, unitWeight]
    change put u.length (word k u) d = _
    by_cases h : d = u.length <;> simp [h, eq_comm]
  | zero => rw [map_zero, Pi.zero_apply, map_zero]
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq, map_add]
  | smul a p hp => rw [map_smul, Pi.smul_apply, hp, map_smul]

theorem select_length_coeff (p : Poly k X) (d : ℕ) (u : List X) :
    selectWt k (fun _ : X => 1) d p u = if u.length = d then p u else 0 := by
  induction p using word_ind with
  | one v =>
    rw [selectWt_word, unitWeight]
    by_cases h : u = v
    · subst v
      split <;> rfl
    · by_cases hd : u.length = d
      · rw [if_pos hd]
        by_cases e : v.length = d
        · rw [if_pos e]
        · rw [if_neg e]
          exact (Finsupp.single_eq_of_ne h).symm
      · rw [if_neg hd]
        by_cases e : v.length = d
        · rw [if_pos e]
          exact Finsupp.single_eq_of_ne h
        · rw [if_neg e]
          rfl
  | zero => simp
  | add p q hp hq => by_cases h : u.length = d <;> simp [map_add, hp, hq, h]
  | smul a p hp => by_cases h : u.length = d <;> simp [map_smul, hp, h]

def polyJet (n : ℕ) (p : Poly k X) : WordJet k X n :=
  trunc n (evalValue (letter k) p)

theorem polyJet_eq_iff (n : ℕ) {p q : Poly k X} :
    polyJet n p = polyJet n q ↔
      ∀ u : List X, u.length < n → p u = q u := by
  rw [polyJet, polyJet, cut_iff_words]
  simp only [evalValue, evalPoly_letters, select_length_coeff, if_true]

@[simp] theorem polyJet_cat (n : ℕ) (p q : Poly k X) :
    polyJet n (cat k X p q) = jMul (polyJet n p) (polyJet n q) := by
  unfold polyJet
  rw [evalValue_cat, trunc_mul]

@[simp] theorem polyJet_add (n : ℕ) (p q : Poly k X) :
    polyJet n (p+q) = jAdd (polyJet n p) (polyJet n q) := by
  unfold polyJet
  rw [evalValue_add, trunc_add]

@[simp] theorem polyJet_smul (n : ℕ) (a : k) (p : Poly k X) :
    polyJet n (a • p) = jScale a (polyJet n p) := by
  unfold polyJet
  rw [evalValue_smul, trunc_scale]

@[simp] theorem polyJet_one (n : ℕ) :
    polyJet (k := k) (X := X) n (word k []) = trunc n fUnit := by
  unfold polyJet
  rw [evalValue_word]
  rfl

@[simp] theorem polyJet_letter (n : ℕ) (x : X) :
    polyJet n (word k [x]) = trunc n (letter k x) := by
  unfold polyJet
  rw [evalValue_word, evalWord_letter]

@[simp] theorem polyJet_rest {m n : ℕ} (h : n ≤ m) (p : Poly k X) :
    rest h (polyJet m p) = polyJet n p := rfl

def flatten {n : ℕ} (J : WordJet k X n) : Poly k X := ∑ d : Fin n, J.val d

@[simp] theorem polyJet_flat {n : ℕ} (J : WordJet k X n) :
    polyJet n (flatten J) = J := by
  apply Subtype.ext
  funext d
  change evalPoly (letter k) (flatten J) d.val = J.val d
  rw [evalPoly_letters, flatten, map_sum, Finset.sum_eq_single d]
  · exact selectWt_id (J.property d)
  · intro j _ he
    apply Finsupp.ext
    intro u
    rw [select_length_coeff]
    split
    next hu =>
      have e : wt (fun _ : X => 1) u ≠ j.val := by
        rw [unitWeight, hu]
        exact fun h => he (Fin.ext h.symm)
      exact homogeneous_support (J.property j) e
    next => rfl
  · simp

theorem polyJet_surj (n : ℕ) : Function.Surjective (polyJet (k := k) (X := X) n) :=
  fun J => ⟨flatten J, polyJet_flat J⟩

def padJet {n : ℕ} (J : WordJet k X n) : WordSeries k X := ⟨pad J.val, pad_good J⟩

@[simp] theorem padJet_cut {m n : ℕ} (h : n ≤ m) (J : WordJet k X m) :
    trunc n (padJet J) = rest h J := by
  rw [← rest_trunc h (padJet J)]
  exact congrArg (rest h) (trunc_pad J)

def JetAug {n : ℕ} (A : X → WordJet k X n) : Prop := Augmented (fun x => padJet (A x))

theorem JetAug.restrict {m n : ℕ} {A : X → WordJet k X m} (hA : JetAug A) (h : n ≤ m) :
    JetAug (fun x => rest h (A x)) := by
  intro x
  change pad (rest h (A x)).val 0 = 0
  by_cases hz : 0 < n
  · rw [pad, dif_pos hz]
    have g := hA x
    change pad (A x).val 0 = 0 at g
    rw [pad, dif_pos (hz.trans_le h)] at g
    exact g
  · rw [pad, dif_neg hz]

def subst {n : ℕ} (A : X → WordJet k X n) (J : WordJet k X n) : WordJet k X n :=
  trunc n (evalValue (fun x => padJet (A x)) (flatten J))

theorem subst_poly {n : ℕ} {A : X → WordJet k X n} (hA : JetAug A) (p : Poly k X) :
    subst A (polyJet n p) = trunc n (evalValue (fun x => padJet (A x)) p) := by
  apply evalValue_input_congr hA
  apply (polyJet_eq_iff n).mp
  exact polyJet_flat _

theorem subst_mul {n : ℕ} {A : X → WordJet k X n} (hA : JetAug A) (P Q : WordJet k X n) :
    subst A (jMul P Q) = jMul (subst A P) (subst A Q) := by
  obtain ⟨p,rfl⟩ := polyJet_surj n P
  obtain ⟨q,rfl⟩ := polyJet_surj n Q
  rw [← polyJet_cat, subst_poly hA, subst_poly hA, subst_poly hA, evalValue_cat, trunc_mul]

theorem subst_add {n : ℕ} {A : X → WordJet k X n} (hA : JetAug A) (P Q : WordJet k X n) :
    subst A (jAdd P Q) = jAdd (subst A P) (subst A Q) := by
  obtain ⟨p,rfl⟩ := polyJet_surj n P
  obtain ⟨q,rfl⟩ := polyJet_surj n Q
  rw [← polyJet_add, subst_poly hA, subst_poly hA, subst_poly hA, evalValue_add, trunc_add]

theorem subst_smul {n : ℕ} {A : X → WordJet k X n} (hA : JetAug A) (a : k)
    (P : WordJet k X n) : subst A (jScale a P) = jScale a (subst A P) := by
  obtain ⟨p,rfl⟩ := polyJet_surj n P
  rw [← polyJet_smul, subst_poly hA, subst_poly hA, evalValue_smul, trunc_scale]

theorem subst_one {n : ℕ} {A : X → WordJet k X n} (hA : JetAug A) :
    subst A (trunc n fUnit) = trunc n fUnit := by
  calc
    subst A (trunc n fUnit) = subst A (polyJet n (word k [])) :=
      congrArg (subst A) (polyJet_one n).symm
    _ = trunc n fUnit := by rw [subst_poly hA, evalValue_word]; rfl

theorem subst_letter {n : ℕ} {A : X → WordJet k X n} (hA : JetAug A) (x : X) :
    subst A (trunc n (letter k x)) = A x := by
  rw [← polyJet_letter, subst_poly hA, evalValue_word, evalWord_letter]
  exact trunc_pad (A x)

theorem subst_rest {m n : ℕ} {A : X → WordJet k X m} (hA : JetAug A) (h : n ≤ m)
    (J : WordJet k X m) :
    rest h (subst A J) = subst (fun x => rest h (A x)) (rest h J) := by
  obtain ⟨p,rfl⟩ := polyJet_surj m J
  rw [polyJet_rest, subst_poly hA, rest_trunc, subst_poly (hA.restrict h)]
  apply evalValue_assign_congr n
  intro x
  rw [padJet_cut h]
  exact (trunc_pad (rest h (A x))).symm

theorem subst_preserves_aug {n : ℕ} {A : X → WordJet k X n} (hA : JetAug A)
    (h : 1 ≤ n) (J : WordJet k X n) :
    rest h (subst A J) = rest h J := by
  obtain ⟨p,rfl⟩ := polyJet_surj n J
  rw [subst_poly hA, rest_trunc, polyJet_rest]
  change trunc 1 (evalValue (fun x => padJet (A x)) p) =
    trunc 1 (evalValue (letter k) p)
  apply evalValue_assign_congr 1
  intro x
  apply Subtype.ext
  funext d
  have e : d.val = 0 := by have := d.isLt; omega
  change (padJet (A x)).val d.val = put 1 (word k [x]) d.val
  rw [e, hA x, put_at, if_neg (by decide)]

#print axioms polyJet_eq_iff
#print axioms polyJet_flat
#print axioms subst_poly
#print axioms subst_mul
#print axioms subst_letter
#print axioms subst_rest
#print axioms subst_preserves_aug

end HigherReconstruction.Moser.InverseLimit

