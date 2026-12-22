import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalCollisionChild31

/-! Canonical finite leaf path: each nonsingleton edge uses the
actual collision equality fibre for that same original leaf.
The first singleton stops the path. No existence is claimed for
another path or an arbitrary labelled nested family. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

inductive CF31ARRTWCanonicalLeafChain31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (i : CFDoubleLabels31 b n) : (B : CF31ARRTWRetainedSubset31 b n) → i ∈ B.val → Type where
  | terminal (B : CF31ARRTWRetainedSubset31 b n) (hi : i ∈ B.val)
      (hsmall : ¬ 1 < (cf31ARRTWCollisionChild31 w B ⟨i,hi⟩).card) :
      CF31ARRTWCanonicalLeafChain31 w i B hi
  | child (B C : CF31ARRTWRetainedSubset31 b n) (hi : i ∈ B.val) (hci : i ∈ C.val)
      (hCB : C.val ⊆ B.val) (hC : C.val = cf31ARRTWCollisionChild31 w B ⟨i,hi⟩)
      (tail : CF31ARRTWCanonicalLeafChain31 w i C hci) :
      CF31ARRTWCanonicalLeafChain31 w i B hi

theorem cf31ARRTWCanonicalLeafChain_exists31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (i : CFDoubleLabels31 b n) (B : CF31ARRTWRetainedSubset31 b n) (hi : i ∈ B.val) :
    Nonempty (CF31ARRTWCanonicalLeafChain31 w i B hi) := by
  classical
  let P (d : ℕ) := ∀ (B : CF31ARRTWRetainedSubset31 b n), B.val.card = d →
    ∀ hi : i ∈ B.val, Nonempty (CF31ARRTWCanonicalLeafChain31 w i B hi)
  have H (d : ℕ) : P d := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro T hT hj
      let A := cf31ARRTWCollisionChild31 w T ⟨i,hj⟩
      have hA : A ⊂ T.val := cf31ARRTWCollisionChild_ssubset31 w T ⟨i,hj⟩
      have hAT : A ⊆ T.val := (ssubset_iff_subset_ne.mp hA).1
      have hiA : i ∈ A := (cf31ARRTWCollisionChild_mem31 w T ⟨i,hj⟩ ⟨i,hj⟩).mpr rfl
      by_cases ha : 1 < A.card
      · let S : CF31ARRTWRetainedSubset31 b n := ⟨A,ha⟩
        have hlt : S.val.card < d := (Finset.card_lt_card hA).trans_le hT.le
        obtain ⟨t⟩ := ih S.val.card hlt S rfl hiA
        exact ⟨.child T S hj hiA hAT rfl t⟩
      · exact ⟨.terminal T hj ha⟩
  exact H B.val.card B rfl hi

#print axioms cf31ARRTWCanonicalLeafChain_exists31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
