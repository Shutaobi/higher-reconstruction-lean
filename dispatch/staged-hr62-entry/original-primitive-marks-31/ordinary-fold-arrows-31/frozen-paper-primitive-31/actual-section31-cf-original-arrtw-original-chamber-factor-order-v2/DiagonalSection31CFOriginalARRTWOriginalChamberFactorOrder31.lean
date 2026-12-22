import HigherReconstruction.DiagonalSection31CFOriginalARRTWInvariantFactorConjugateAt31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWInvariantFactorHeights31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWRetainedGroundOrder31

/-! The exact doubled half-plane/real-axis chamber signs at the actual
separating retained factor, not comparisons between collapsed root
coordinates. The upper/reflected pair cannot have zero imaginary
separation in its invariant factor; two distinct original ground
labels have equal zero imaginary part and strict real order there. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWOriginalAerialPairSeparatedHeight31
    (B : CF31ARRTWRetainedSubset31 b n)
    (hB : B.val.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = B.val)
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (i : Fin (b+1)) (hi : .inl i ∈ B.val) (hj : .inr (.inl i) ∈ B.val)
    (sep : (w B).val ⟨.inl i,hi⟩ ≠ (w B).val ⟨.inr (.inl i),hj⟩) :
    ((w B).val ⟨.inr (.inl i),hj⟩).2 < ((w B).val ⟨.inl i,hi⟩).2 := by
  let p := (w B).val ⟨.inl i,hi⟩
  let q := (w B).val ⟨.inr (.inl i),hj⟩
  obtain ⟨_,h⟩ := cf31ARRTWInvariantFactor_conjugateAt31 B hB w hw ⟨.inl i,hi⟩
  have mirrorEq : q = bar p := h
  have hn : 0 ≤ p.2 := cf31ARRTWInvariantFactor_aerialHeight31 B hB i hi w hw
  have hz : p.2 ≠ 0 := by
    intro z
    have e : p = bar p := by
      apply Prod.ext
      · rfl
      · change p.2 = -p.2
        rw [z,neg_zero]
    exact sep (e.trans mirrorEq.symm)
  have hp : 0 < p.2 := lt_of_le_of_ne hn hz.symm
  have eq : q.2 = -p.2 := congrArg Prod.snd mirrorEq
  change q.2 < p.2
  rw [eq]
  exact (neg_lt_zero.mpr hp).trans hp

theorem cf31ARRTWOriginalGroundPairSeparatedOrder31
    (B : CF31ARRTWRetainedSubset31 b n)
    (hB : B.val.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = B.val)
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (i j : Fin n) (hij : i < j) (hi : .inr (.inr i) ∈ B.val) (hj : .inr (.inr j) ∈ B.val)
    (sep : (w B).val ⟨.inr (.inr i),hi⟩ ≠ (w B).val ⟨.inr (.inr j),hj⟩) :
    ((w B).val ⟨.inr (.inr i),hi⟩).1 < ((w B).val ⟨.inr (.inr j),hj⟩).1 := by
  have he := cf31ARRTWRetainedGround_order31 B i j hi hj hij.le w hw
  exact lt_of_le_of_ne he (fun e => sep (Prod.ext e
    ((cf31ARRTWInvariantFactor_groundHeight31 B hB i hi w hw).trans
      (cf31ARRTWInvariantFactor_groundHeight31 B hB j hj w hw).symm)))

#print axioms cf31ARRTWOriginalAerialPairSeparatedHeight31
#print axioms cf31ARRTWOriginalGroundPairSeparatedOrder31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
