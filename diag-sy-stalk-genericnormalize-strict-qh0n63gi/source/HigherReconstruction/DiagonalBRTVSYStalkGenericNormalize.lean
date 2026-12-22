import HigherReconstruction.DiagonalBRTVSYStalkGenericRaw

/-!
# Scalar-unit normalization of the whole raw coface

Peeling the first letter expresses the old merge and last faces as the
negative smaller coface on the literal precomposed cochain, together
with three displayed action/merge terms. This gives all-slot vanishing
without trying to make any single unnormalized face descend.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericNormalize

open scoped BigOperators TensorProduct
open GenericRaw

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

private theorem insert_scalar (M : Coh R) (n : ℕ) (c : k) :
    insert k M n (algebraMap k R c) = 0 := by
  have H : letter k (algebraMap k R c) = 0 :=
    (Submodule.Quotient.mk_eq_zero (LinearMap.range (Algebra.linearMap k R))).mpr
      (LinearMap.mem_range.mpr ⟨c, rfl⟩)
  unfold insert
  rw [H, map_zero]

private theorem insert_smul (M : Coh R) (n : ℕ) (c : k) (r : R) :
    insert k M n (c • r) = c • insert k M n r := by
  have H : letter k (c • r) = c • letter k r :=
    (LinearMap.range (Algebra.linearMap k R)).mkQ.map_smul c r
  unfold insert
  rw [H, map_smul]

private theorem source_scalar (M : Coh R) (c : k) (x : stage k M 0) :
    action k M (algebraMap k R c) x = c • x :=
  StalkStages.acts_scalar k M 0 c x

/-- A represented scalar-unit letter makes the whole packed word zero. -/
theorem pack_vanish (M : Coh R) (c : k) (x : stage k M 0) :
    ∀ (n : ℕ) (w : Fin n → R) (j : Fin n),
      w j = algebraMap k R c → pack k M n w x = 0 := by
  intro n
  induction n with
  | zero =>
      intro _ j
      exact Fin.elim0 j
  | succ n ih =>
      intro w j
      refine Fin.cases
        (motive := fun j => w j = algebraMap k R c → pack k M (n + 1) w x = 0)
        ?_ (fun i => ?_) j
      · intro hj
        rw [pack_succ, hj, insert_scalar, LinearMap.zero_apply]
      · intro hi
        have hz : pack k M n (Fin.tail w) x = 0 := ih (Fin.tail w) i hi
        rw [pack_succ, hz, map_zero]

private theorem raw_formula (n t : ℕ) (g : RowAt k M N n t)
    (w : Fin (n + 1) → R) (x : stage k M 0) :
    raw k n t g w x =
      -(StalkStages.acts k N t (w 0) (g (pack k M n (Fin.tail w) x))) +
        (∑ i : Fin n, eps k i.val • g (pack k M n (merge n i w) x)) +
        eps k n • g (actedWord k M n w x) := rfl

private theorem raw_zero (n t : ℕ) (w : Fin (n + 1) → R) (x : stage k M 0) :
    raw k n t (0 : RowAt k M N n t) w x = 0 := by
  rw [raw_formula]
  simp

/-- Read the actual input linear map after fixing one represented
left reduced letter, not after choosing a new row. -/
def onHead (n t : ℕ) (g : RowAt k M N (n + 1) t) (r : R) : RowAt k M N n t :=
  g.comp (insert k M n r)

/-- Peeling one raw input letter. The negative smaller coface accounts
for all shifted interior faces and for the last face. -/
theorem raw_cons (n t : ℕ) (g : RowAt k M N (n + 1) t) (r : R)
    (w : Fin (n + 1) → R) (x : stage k M 0) :
    raw k (n + 1) t g (Fin.cons r w) x =
      -(raw k n t (onHead k n t g r) w x) -
        StalkStages.acts k N t r (g (pack k M (n + 1) w x)) +
        g (insert k M n (r * w 0) (pack k M n (Fin.tail w) x)) -
        StalkStages.acts k N t (w 0) (g (insert k M n r (pack k M n (Fin.tail w) x))) := by
  rw [raw_formula, raw_formula, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.tail_cons, Fin.val_zero, eps_zero, one_smul,
    merge_zero_cons, merge_succ_cons, pack_cons, actedWord_cons, onHead,
    LinearMap.comp_apply, Fin.val_succ, eps_succ, neg_smul, Finset.sum_neg_distrib]
  abel

private theorem raw_head_scalar (n t : ℕ) (g : RowAt k M N (n + 1) t) (c : k)
    (w : Fin (n + 1) → R) (x : stage k M 0) :
    raw k (n + 1) t g (Fin.cons (algebraMap k R c) w) x = 0 := by
  have hg : onHead k n t g (algebraMap k R c) = 0 := by
    unfold onHead
    rw [insert_scalar, LinearMap.comp_zero]
  have hm : algebraMap k R c * w 0 = c • w 0 := (Algebra.smul_def c (w 0)).symm
  rw [raw_cons, hg, raw_zero, hm, insert_smul, StalkStages.acts_scalar, pack_succ,
    insert_scalar]
  simp

/-- Actual scalar-unit vanishing in every raw slot and every target
stage, proved by the preceding recurrence on the literal cochain. -/
theorem raw_unit (t : ℕ) (c : k) :
    ∀ (n : ℕ) (g : RowAt k M N n t) (w : Fin (n + 1) → R) (x : stage k M 0)
      (j : Fin (n + 1)), w j = algebraMap k R c → raw k n t g w x = 0 := by
  intro n
  induction n with
  | zero =>
      intro g w x j hj
      have hj0 : j = 0 := Subsingleton.elim _ _
      subst j
      rw [raw_formula]
      simp only [Fin.sum_univ_zero, add_zero, eps_zero, one_smul, pack, actedWord,
        LinearMap.id_apply, hj, StalkStages.acts_scalar, source_scalar, map_smul,
        neg_add_cancel]
  | succ n ih =>
      intro g w
      refine Fin.consCases (P := fun v => ∀ (x : stage k M 0) (j : Fin (n + 2)),
        v j = algebraMap k R c → raw k (n + 1) t g v x = 0) ?_ w
      intro r v x j
      refine Fin.cases (motive := fun j =>
        (Fin.cons r v) j = algebraMap k R c → raw k (n + 1) t g (Fin.cons r v) x = 0)
        ?_ (fun i => ?_) j
      · intro hj
        rw [Fin.cons_zero] at hj
        rw [hj]
        exact raw_head_scalar k n t g c v x
      · intro hi
        rw [Fin.cons_succ] at hi
        have hz : pack k M (n + 1) v x = 0 := pack_vanish k M c x (n + 1) v i hi
        have hrec : raw k n t (onHead k n t g r) v x = 0 :=
          ih (onHead k n t g r) v x i hi
        rw [raw_cons, hrec, hz, map_zero, map_zero, neg_zero, zero_sub, neg_zero,
          zero_add]
        cases i using Fin.cases with
        | zero =>
            have hm : r * v 0 = c • r := by
              rw [hi, mul_comm r (algebraMap k R c), ← Algebra.smul_def]
            rw [hm, insert_smul, LinearMap.smul_apply, map_smul, hi,
              StalkStages.acts_scalar, sub_self]
        | succ i =>
            have htail : pack k M n (Fin.tail v) x = 0 :=
              pack_vanish k M c x n (Fin.tail v) i hi
            simp only [htail, map_zero, sub_self]

#print axioms pack_vanish
#print axioms raw_cons
#print axioms raw_unit

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericNormalize
end
