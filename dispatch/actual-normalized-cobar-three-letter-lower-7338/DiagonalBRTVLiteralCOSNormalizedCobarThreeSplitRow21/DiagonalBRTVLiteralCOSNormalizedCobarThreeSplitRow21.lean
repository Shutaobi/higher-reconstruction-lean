import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarFirstSeparatorPair21

/-! The exact uncut row of the original three-letter cube. The two
proper separator terms are displayed with their original signs; the
bar insertion is retained as the actual lower term, not discarded. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

private theorem bareSplit_threeLetter21 (a b c : Sigma J) :
    ((splits [a,b,c]).map fun p => bareCobSplit21 k p.1 p.2).sum =
      bareCobSplit21 k [a] [b,c] + bareCobSplit21 k [a,b] [c] := by
  have hs : splits [a,b,c] = [([], [a,b,c]), ([a], [b,c]), ([a,b], [c]), ([a,b,c], [])] := rfl
  have h0 : bareCobOneBlock21 k ([] : List (Sigma J)) = 0 := by simp [bareCobOneBlock21]
  have hL : bareCobSplit21 k [] [a,b,c] = 0 := by rw [bareCobSplit21,h0,zero_mul,smul_zero]
  have hR : bareCobSplit21 k [a,b,c] [] = 0 := by rw [bareCobSplit21,h0,mul_zero,smul_zero]
  rw [hs]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hL,hR,add_zero,zero_add]

theorem normalizedCobDifferential_threeUncut21 (st : StrictMinimal (susp J) u m) (a b c : Sigma J) :
    normalizedCobDifferential21 u st (projectedCobOneBlock21 (k:=k) u [a,b,c]) =
      projectedCobOneBlockLinear21 (k:=k) u (insertionBar (susp J) m (word [a,b,c])) +
        koszulSign k (susp J a+1) •
          (projectedCobOneBlock21 (k:=k) u [a] * projectedCobOneBlock21 (k:=k) u [b,c]) +
        koszulSign k (susp J a+susp J b+1) •
          (projectedCobOneBlock21 (k:=k) u [a,b] * projectedCobOneBlock21 (k:=k) u [c]) := by
  let X := projectedCobOneBlock21 (k:=k) u [a] * projectedCobOneBlock21 (k:=k) u [b,c]
  let Y := projectedCobOneBlock21 (k:=k) u [a,b] * projectedCobOneBlock21 (k:=k) u [c]
  let R := projectedCobOneBlockLinear21 (k:=k) u (insertionBar (susp J) m (word [a,b,c]))
  let s := koszulSign k (susp J a)
  let t := koszulSign k (susp J a+susp J b)
  let w : NonemptyBlock21 J := ⟨[a,b,c],by simp⟩
  have hd1 : degree (susp J) [a]+1-1 = susp J a := by simp [degree]
  have hd2 : degree (susp J) [a,b]+1-1 = susp J a+susp J b := by simp [degree]
  have hJ : normalizedBlockMk21 (k:=k) u
      (bareCobOneBlockLinear21 k (insertionBar (susp J) m (word [a,b,c]))) = R := rfl
  have hX : -(s • X) = koszulSign k (susp J a+1) • X :=
    (neg_smul s X).symm.trans
      (congrArg (fun r : k => r • X) (BarDesuspension.neg_sign (susp J a)))
  have hY : -(t • Y) = koszulSign k (susp J a+susp J b+1) • Y :=
    (neg_smul t Y).symm.trans
      (congrArg (fun r : k => r • Y) (BarDesuspension.neg_sign (susp J a+susp J b)))
  calc
    _ = normalizedCobDifferential21 u st (normalizedBlock21 (k:=k) u w) :=
      congrArg (fun x : NormalizedBlockAlgebra21 k u => normalizedCobDifferential21 u st x)
        (projectedCobOneBlock_nonempty21 u [a,b,c] w.property)
    _ = projectedCobBlockDifferential21 u m [a,b,c] := normalizedCobDifferential_block21 u st w
    _ = R - (s • X + t • Y) := by
      rw [projectedCobBlockDifferential21,bareCobBlockDifferential21,bareSplit_threeLetter21,
        map_sub,hJ,map_add,projectedCobSplit_read21 u [a] [b,c],projectedCobSplit_read21 u [a,b] [c],hd1,hd2]
    _ = R + -(s • X) + -(t • Y) := by abel
    _ = _ := congrArg₂ (fun l r : NormalizedBlockAlgebra21 k u => R+l+r) hX hY

#print axioms normalizedCobDifferential_threeUncut21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
