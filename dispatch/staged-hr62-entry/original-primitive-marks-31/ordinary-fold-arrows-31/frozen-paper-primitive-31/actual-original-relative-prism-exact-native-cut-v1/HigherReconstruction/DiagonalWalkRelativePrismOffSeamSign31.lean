import HigherReconstruction.DiagonalWalkFaces

/-! Uniform sign of an off-seam unary or binary term in the
relative bar prism. The actual coefficient equality and index
transport are separate: this calculation changes no word. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights

private theorem twistCompPrism31 {A : Type*} [AddCommGroup A] (a b : ℤ) (z : A) :
    twist a (twist b z) = twist (a+b) z := by
  by_cases ha : a%2=0
  · by_cases hb : b%2=0
    · have hc : (a+b)%2=0 := by omega
      simp only [twist,if_pos ha,if_pos hb,if_pos hc]
    · have hc : ¬ (a+b)%2=0 := by omega
      simp only [twist,if_pos ha,if_neg hb,if_neg hc]
  · by_cases hb : b%2=0
    · have hc : ¬ (a+b)%2=0 := by omega
      simp only [twist,if_neg ha,if_pos hb,if_neg hc]
    · have hc : (a+b)%2=0 := by omega
      simp only [twist,if_neg ha,if_neg hb,if_pos hc,neg_neg]

theorem offSeamPrismPair_sign31 {A : Type*} [AddCommGroup A]
    (t q r offset faceSign eps : ℤ) (z : A) :
    twist (t+r) (twist (faceSign+(q-(1-eps)+r+offset)) z) +
      twist (faceSign+(q+(r-1)+offset)) (twist (t+eps+r-1) z)=0 := by
  rw [twistCompPrism31,twistCompPrism31]
  have e : t+r+(faceSign+(q-(1-eps)+r+offset)) =
      (faceSign+(q+(r-1)+offset)+(t+eps+r-1))+1 := by ring
  rw [e,twist_succ,neg_add_cancel]

#print axioms offSeamPrismPair_sign31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
