import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticSourceAdditive31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticTargetMixedResidue31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticWordFlatSum31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticFirstInsertion31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticSecondInsertion31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticThirdInsertion31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticM3TargetFlat31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticProductInsertionCross31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticNestedM2Cancel31

/-! Match the five actual source insertion derivatives with the target
half's same eight Flat products. The other terms are exactly the five
lifted Stasheff terms: the two nested-M₂ pairs and the cross term have
separate literal vanishing proofs on this word. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)

private theorem koszulQuarticSource_additiveMatchSigned31
    {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    {c₁ c₂ c₄ : K}
    {d₁ d₂ d₃ d₄ d₅ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ y₁ y₂ y₃ y₄ y₅
      l₁ l₂ l₃ l₄ kL kR : X}
    (h₁ : d₁ + ((-c₁) • t₁ + (-c₂) • t₂) = l₁ + (y₁ + kL))
    (h₂ : d₂ + (t₃ + (-c₄) • t₄) = l₂ + (y₂ + l₃))
    (h₃ : d₃ + (t₅ + t₆) = kR + (y₃ + l₄))
    (h₄ : d₄ - t₇ = y₄) (h₅ : d₅ + t₈ = y₅)
    (hL : l₁ + l₂ = 0) (hR : l₃ + l₄ = 0) (hK : kL + kR = 0) :
    d₁ + d₂ + d₃ + d₄ + d₅ =
      (c₁ • t₁ + c₂ • t₂ - t₃ + c₄ • t₄ - t₅ - t₆ + t₇ - t₈) +
        (y₁ + y₂ + y₃ + y₄ + y₅) := by
  have e₁ : (-c₁) • t₁ = -(c₁ • t₁) := neg_smul c₁ t₁
  have e₂ : (-c₂) • t₂ = -(c₂ • t₂) := neg_smul c₂ t₂
  have e₄ : (-c₄) • t₄ = -(c₄ • t₄) := neg_smul c₄ t₄
  rw [e₁,e₂] at h₁
  rw [e₄] at h₂
  exact koszulQuarticSource_additiveMatch31 h₁ h₂ h₃ h₄ h₅ hL hR hK

theorem actualKoszulQuarticSourceFlat_matched31 {p q r s n : ℤ}
    (g : KoszulQuarticDegreeFrame31 p q r s n)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    let T := actualKoszulQuarticWordTerms31 A g x y z w
    Square.diff b (into b false (n+1) T.i1) +
      Square.diff b (into b false (n+1) T.i2) +
      Square.diff b (into b false (n+1) T.i3) +
      Square.diff b (into b false (n+1) T.j1) +
      Square.diff b (into b false (n+1) T.j2) =
        actualKoszulQuarticTargetMixedResidue31 A g x y z w +
          into b false ((n+1)+1) (A.s ((n+1)+1) T.stasheff) := by
  have exy := g.xy
  have eyz := g.yz
  have ezw := g.zw
  have el := g.xyz
  have er := g.yzw
  have ht := g.total
  have el' : p+(g.v+1)=(g.a+1)+1 := by omega
  have er' : q+(g.l+1)=(g.c+1)+1 := by omega
  have hiL : ((g.a+1)+1)+s=((n+1)+1)+1 := by omega
  have hiC : (g.u+1)+(g.l+1)=((n+1)+1)+1 := by omega
  have hiR : p+((g.c+1)+1)=((n+1)+1)+1 := by omega
  have hjL : (g.a+1)+s=(n+1)+1 := by omega
  have hjR : p+(g.c+1)=(n+1)+1 := by omega
  have h₁ := koszulQuarticFirstInsertion_balance31 A exy ezw el hiL hiC x y z w
  have h₂ := koszulQuarticSecondInsertion_balance31 A eyz el' er hiL hiR x y z w
  have h₃ := koszulQuarticThirdInsertion_balance31 A ezw exy er' hiC hiR x y z w
  have h₄ := koszulQuarticM3TargetLeft_flatBalance31 A exy eyz el el' hjL x y z w
  have h₅ := koszulQuarticM3TargetRight_flatBalance31 A eyz ezw er er' hjR x y z w
  have hL := congrArg (⇑(into b false ((n+1)+1)))
    (koszulQuarticNestedM2_first_zero31 A (n:=n+1) exy eyz el el' hiL x y z w)
  have hR := congrArg (⇑(into b false ((n+1)+1)))
    (koszulQuarticNestedM2_last_zero31 A (n:=n+1) eyz ezw er er' hiR x y z w)
  simp only [map_add,map_smul,map_zero] at hL hR
  have hK := koszulQuarticProductInsertionCross_zero31 A (n:=n+1) exy ezw hiC hiC x y z w
  dsimp only
  rw [koszulQuarticWordFlat_stasheffLiftSum31]
  unfold actualKoszulQuarticTargetMixedResidue31
  dsimp only [actualKoszulQuarticWordTerms31]
  simp only [koszulQuarticFlatDiff_smul31,koszulQuarticFlatLift_smul31]
  exact koszulQuarticSource_additiveMatchSigned31 (K:=k)
    (c₁:=koszulSign k ((p-1)+(q-1))) (c₂:=koszulSign k ((p-1)+(q-1)+(r-1)))
    (c₄:=koszulSign k ((q-1)+(r-1))) h₁ h₂ h₃ h₄ h₅ hL hR hK

#print axioms actualKoszulQuarticSourceFlat_matched31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
