import HigherReconstruction.MoserFormalJetAlgebra
import HigherReconstruction.MoserJetAlgebraicPoints

/-! The actual augmentation and the actual unit are fixed by formal flow. -/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit
open Matrix Finset Finset.Nat
open HigherReconstruction.Moser.FormalFlow
open scoped Matrix PowerSeries

variable {k X j : Type*} [Field k] {n : ℕ}

private theorem cat_empty_coeff (p q : Poly k X) : (cat k X p q) [] = p [] * q [] := by
  classical
  induction p using word_ind with
  | one u =>
    induction q using word_ind with
    | one v => rw [cat_word]; cases u <;> cases v <;> simp [word]
    | zero => simp
    | add _ _ hp hq => simp [map_add, hp, hq, mul_add]
    | smul _ _ hp => simp [map_smul, hp, mul_left_comm]
  | zero => simp
  | add _ _ hp hq => simp [map_add, LinearMap.add_apply, hp, hq, add_mul]
  | smul _ _ hp => simp [map_smul, LinearMap.smul_apply, hp, mul_assoc]

theorem aug_mul (P Q : JetVec k X n) :
    augWordLin k X n (jProduct P Q) = augWordLin k X n P * augWordLin k X n Q := by
  rw [augWord_eq, augWord_eq, augWord_eq]
  by_cases h : 0 < n
  · rw [pad, dif_pos h]
    change (times (pad P.val) (pad Q.val) 0) [] =
      (pad P.val 0) [] * (pad Q.val 0) []
    simpa [times] using cat_empty_coeff (pad P.val 0) (pad Q.val 0)
  · simp [pad, h]

theorem flatten_empty (P : JetVec k X n) :
    flatten P [] = augWordLin k X n P := by
  classical
  rw [augWord_eq]
  simp only [flatten, Finsupp.finset_sum_apply]
  by_cases h : 0 < n
  · rw [pad, dif_pos h]
    refine Finset.sum_eq_single_of_mem (⟨0,h⟩ : Fin n) (Finset.mem_univ _) fun d _ hd => ?_
    exact homogeneous_support (P.property d) (by
      change 0 ≠ d.val
      intro he
      exact hd (Fin.ext he.symm))
  · have hn : n = 0 := Nat.eq_zero_of_not_pos h
    subst n
    simp [pad]

theorem derivation_aug_zero (D : AugJetDerivation k X n) (P : JetVec k X n) :
    augWordLin k X n (D.toLin P) = 0 := by
  obtain ⟨p,rfl⟩ := polyJet_surj n P
  change augWordLin k X n (D.toLin (polyJetLin k X n p)) = 0
  induction p using word_ind with
  | one w =>
    induction w with
    | nil => rw [derivation_unit_zero, map_zero]
    | cons x w ih =>
      have e : polyJetLin k X n (word k (x::w)) =
          jProduct (polyJetLin k X n (word k [x])) (polyJetLin k X n (word k w)) := by
        change polyJet n (word k (x::w)) = jMul (polyJet n (word k [x])) (polyJet n (word k w))
        rw [← polyJet_cat, cat_word]
        rfl
      rw [e, D.leibniz, map_add, aug_mul, aug_mul, ih, ← flatten_empty, D.letter_aug,
        zero_mul, mul_zero, zero_add]
  | zero => rw [map_zero (polyJetLin k X n), map_zero, map_zero]
  | add _ _ hp hq => simp only [map_add, hp, hq, add_zero]
  | smul _ _ hp => simp only [map_smul, hp, smul_zero]

variable [CharZero k]

theorem backward_of_killed (D : ℕ → Module.End k (JetVec k X n))
    (P : JetVec k X n) (h : ∀ s, D s P = 0) :
    runAt (backward D) P = constant P := by
  have e : HigherReconstruction.Moser.FormalFlow.deriv (k:=k) (runAt (backward D) P) = 0 := by
    rw [backward_run_deriv]
    funext s
    simp [binConv, evalPair, runAt, h]
  rw [deriv_zero_iff] at e
  simpa [runAt, backward] using e

theorem backward_aug (D : ℕ → AugJetDerivation k X n) (P : JetVec k X n) :
    (fun s => augWordLin k X n (backward (fun r => (D r).toLin) s P)) =
      constant (augWordLin k X n P) := by
  let G := backward (fun r => (D r).toLin)
  have e : ∀ s (P : JetVec k X n), augWordLin k X n (G s P) =
      constant (augWordLin k X n P) s := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      cases s with
      | zero => intro P; simp [G, backward, constant]
      | succ s =>
        intro P
        let A := augWordLin k X n
        have h := congrFun (backward_run_deriv (fun r => (D r).toLin) P) s
        change ((s+1 : ℕ) : k) • G (s+1) P =
          -binConv evalPair G (runAt (fun r => (D r).toLin) P) s at h
        have z := congrArg A h
        rw [map_smul, map_neg] at z
        have zz : A (binConv evalPair G (runAt (fun r => (D r).toLin) P) s) = 0 := by
          unfold binConv
          rw [map_sum]
          apply Finset.sum_eq_zero
          intro i hi
          have hil : i.1 < s+1 := by
            have := mem_antidiagonal.mp hi
            omega
          change A (G i.1 ((D i.2).toLin P)) = 0
          rw [ih i.1 hil, derivation_aug_zero]
          simp [constant]
        rw [zz, neg_zero] at z
        have hn : ((s+1 : ℕ) : k) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
        simpa [constant] using (smul_eq_zero.mp z).resolve_left hn
  exact funext (fun s => e s P)

theorem backward_unit (D : ℕ → AugJetDerivation k X n) :
    runAt (backward (fun r => (D r).toLin)) (trunc n fUnit : JetVec k X n) =
      constant (V := JetVec k X n) (trunc n fUnit) := by
  apply backward_of_killed
  intro s
  rw [← polyJet_one n]
  exact derivation_unit_zero (D s)

#print axioms backward_unit
#print axioms backward_aug
end HigherReconstruction.Moser.InverseLimit
