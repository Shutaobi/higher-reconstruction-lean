import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureProject31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWPairEllipsoidDirection31

/-! Restricting the original all-subset ARRTW tuple leaves the ordered
direction of a retained two-label factor unchanged. The factor is
literally the mapped two-element subset; no closure-chart or smoothness
assertion is needed for this identity. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b m c n : ℕ}

private theorem cf31ARRTWRetainedCoordinate_congr31
    (w : CF31ARRTWEllipsoidProduct31 b m)
    {S T : CF31ARRTWRetainedSubset31 b m} (i : ↥S.val) (j : ↥T.val)
    (hS : S = T) (hi : i.val = j.val) :
    (w S).val i = (w T).val j := by
  subst T
  have h : i = j := Subtype.ext hi
  exact congrArg (w S).val h

theorem cf31ARRTWPairDirection_restrict31
    (σ : CFDoubleLabels31 c n ↪ CFDoubleLabels31 b m)
    (p : CFDoubleOpenPair31 c n) (q : CFDoubleOpenPair31 b m)
    (h₀ : σ p.val.1 = q.val.1) (h₁ : σ p.val.2 = q.val.2)
    (w : CF31ARRTWEllipsoidProduct31 b m) :
    cf31ARRTWPairDirection31 p
        (cf31ARRTWEllipsoidProduct_restrict31 σ w (cf31ARRTWPairSubset31 p)) =
      cf31ARRTWPairDirection31 q (w (cf31ARRTWPairSubset31 q)) := by
  let S := cf31ARRTWPairSubset31 p
  let T := cf31ARRTWPairSubset31 q
  have hS : cf31ARRTWRetainedImage31 σ S = T := by
    apply Subtype.ext
    change ({p.val.1,p.val.2} : Finset (CFDoubleLabels31 c n)).map σ = {q.val.1,q.val.2}
    ext t
    simp only [Finset.mem_map,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨j,hj | hj,rfl⟩
      · exact Or.inl ((congrArg (fun j => σ j) hj).trans h₀)
      · exact Or.inr ((congrArg (fun j => σ j) hj).trans h₁)
    · rintro (h | h)
      · exact ⟨p.val.1,Or.inl rfl,h₀.trans h.symm⟩
      · exact ⟨p.val.2,Or.inr rfl,h₁.trans h.symm⟩
  have hRead (i : ↥S.val) (j : ↥T.val) (hi : σ i.val = j.val) :
      (cf31ARRTWEllipsoidProduct_restrict31 σ w S).val i = (w T).val j := by
    change (w (cf31ARRTWRetainedImage31 σ S)).val
      ⟨σ i.val,Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩⟩ = (w T).val j
    exact cf31ARRTWRetainedCoordinate_congr31 w _ j hS hi
  have hFirst := hRead (cf31ARRTWPairFirst31 p) (cf31ARRTWPairFirst31 q) h₀
  have hSecond := hRead (cf31ARRTWPairSecond31 p) (cf31ARRTWPairSecond31 q) h₁
  unfold cf31ARRTWPairDirection31 cf31ARRTWPairGap31
  rw [hFirst,hSecond]

#print axioms cf31ARRTWPairDirection_restrict31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
