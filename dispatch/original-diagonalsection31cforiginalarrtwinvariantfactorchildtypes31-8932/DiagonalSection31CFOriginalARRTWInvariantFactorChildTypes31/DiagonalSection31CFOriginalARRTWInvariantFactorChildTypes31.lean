import HigherReconstruction.DiagonalSection31CFOriginalARRTWInvariantFactorConjugateAt31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWInvariantFactorHeights31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalCollisionChild31
import Mathlib.Tactic.Linarith

/-! In an original finite real parent, a collision child at a strictly
positive height is a genuine upper-aerial child. No lower reflection
or real ground label may enter it. At height zero the child is
reflection-invariant. These are exact constraints on the actual
original labels of the canonical closure, not on a chosen tree. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWInvariantFactor_positiveChild_upper31
    (B : CF31ARRTWRetainedSubset31 b n)
    (hB : B.val.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = B.val)
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (c : ↥B.val) (hc : 0 < ((w B).val c).2) :
    ∀ i ∈ cf31ARRTWCollisionChild31 w B c, ∃ j : Fin (b+1), i = .inl j := by
  intro i hi
  have hsub := (ssubset_iff_subset_ne.mp (cf31ARRTWCollisionChild_ssubset31 w B c)).1
  have hBi : i ∈ B.val := hsub hi
  let I : ↥B.val := ⟨i,hBi⟩
  have e : (w B).val I = (w B).val c := (cf31ARRTWCollisionChild_mem31 w B c I).mp hi
  rcases i with j | (j | j)
  · exact ⟨j,rfl⟩
  · obtain ⟨hJ,eJ⟩ := cf31ARRTWInvariantFactor_conjugateAt31 B hB w hw I
    have hj : .inl j ∈ B.val := hJ
    have hpos : 0 ≤ ((w B).val ⟨.inl j,hj⟩).2 := cf31ARRTWInvariantFactor_aerialHeight31 B hB j hj w hw
    have E : ((w B).val ⟨.inl j,hj⟩).2 = -((w B).val c).2 := by
      exact congrArg (fun v : ℝ × ℝ => v.2) (eJ.trans (congrArg bar e))
    exact False.elim (by linarith only [hc,hpos,E])
  · have hz : ((w B).val I).2 = 0 := cf31ARRTWInvariantFactor_groundHeight31 B hB j hBi w hw
    have hc' : ((w B).val c).2 = 0 := (congrArg (fun v : ℝ × ℝ => v.2) e).symm.trans hz
    exact False.elim (hc.ne' hc')

theorem cf31ARRTWInvariantFactor_zeroHeightChild_invariant31
    (B : CF31ARRTWRetainedSubset31 b n)
    (hB : B.val.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = B.val)
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (c : ↥B.val) (hc : ((w B).val c).2 = 0) :
    (cf31ARRTWCollisionChild31 w B c).map (cf31ARRTWDoubledConjugate31 b n).toEmbedding =
      cf31ARRTWCollisionChild31 w B c := by
  let S := cf31ARRTWCollisionChild31 w B c
  let f := (cf31ARRTWDoubledConjugate31 b n).toEmbedding
  have barE : bar ((w B).val c) = (w B).val c := by
    apply Prod.ext
    · rfl
    · change -((w B).val c).2 = ((w B).val c).2
      rw [hc,neg_zero]
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    have hsub := (ssubset_iff_subset_ne.mp (cf31ARRTWCollisionChild_ssubset31 w B c)).1
    let J : ↥B.val := ⟨j,hsub hj⟩
    have e := (cf31ARRTWCollisionChild_mem31 w B c J).mp hj
    obtain ⟨hJ,eJ⟩ := cf31ARRTWInvariantFactor_conjugateAt31 B hB w hw J
    exact (cf31ARRTWCollisionChild_mem31 w B c ⟨f j,hJ⟩).mpr
      (eJ.trans ((congrArg bar e).trans barE))
  · change S.card ≤ (S.map f).card
    rw [Finset.card_map]

#print axioms cf31ARRTWInvariantFactor_positiveChild_upper31
#print axioms cf31ARRTWInvariantFactor_zeroHeightChild_invariant31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
