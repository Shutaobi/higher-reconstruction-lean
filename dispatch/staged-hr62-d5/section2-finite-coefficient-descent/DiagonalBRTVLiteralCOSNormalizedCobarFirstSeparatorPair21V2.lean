import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarEtaLinear21

/-! The first eligible separator on the original two-letter slice.
The split term has sign (-1)^(susp(a)+1), and the other term is
literally in the image of the original singleton map. The clean
coordinate reads identify the uncut and cut monomials. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

private theorem insertionBar_twoLetter21 (hm : ContactDescent.Small.Minimal (susp J) m) (a b : Sigma J) :
    insertionBar (susp J) m (word [a,b]) = letter (m [a,b]) := by
  have hs : insertionSites [a,b] = [([], [a], [b]), ([], [a,b], []), ([a], [b], [])] := rfl
  have hL : insertAt (susp J) m ([],[a],[b]) = 0 := by
    unfold insertAt
    rw [hm.unary a,map_zero,mul_zero,zero_mul,smul_zero]
  have hR : insertAt (susp J) m ([a],[b],[]) = 0 := by
    unfold insertAt
    rw [hm.unary b,map_zero,mul_zero,zero_mul,smul_zero]
  have hM : insertAt (susp J) m ([],[a,b],[]) = letter (m [a,b]) := by
    change koszulSign k 0 • (word [] * letter (m [a,b]) * word []) = _
    rw [BarDesuspension.sign_zero,one_smul,word_nil,one_mul,mul_one]
  rw [insertionBar_word,hs]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hL,hM,hR,add_zero,zero_add]

private theorem bareSplit_twoLetter21 (a b : Sigma J) :
    ((splits [a,b]).map fun p => bareCobSplit21 k p.1 p.2).sum = bareCobSplit21 k [a] [b] := by
  have hs : splits [a,b] = [([], [a,b]), ([a], [b]), ([a,b], [])] := rfl
  have h0 : bareCobOneBlock21 k ([] : List (Sigma J)) = 0 := by simp [bareCobOneBlock21]
  have hL : bareCobSplit21 k [] [a,b] = 0 := by rw [bareCobSplit21,h0,zero_mul,smul_zero]
  have hR : bareCobSplit21 k [a,b] [] = 0 := by rw [bareCobSplit21,h0,mul_zero,smul_zero]
  rw [hs]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hL,hR,add_zero,zero_add]

private theorem differential_projectedBlock21 (st : StrictMinimal (susp J) u m)
    (b : NonemptyBlock21 J) :
    normalizedCobDifferential21 u st (projectedCobOneBlock21 (k:=k) u b.val) =
      projectedCobBlockDifferential21 u m b.val :=
  (congrArg (fun z : NormalizedBlockAlgebra21 k u => normalizedCobDifferential21 u st z)
    (projectedCobOneBlock_nonempty21 u b.val b.property)).trans
      (normalizedCobDifferential_block21 u st b)

theorem normalizedCobDifferential_twoLetter21 (st : StrictMinimal (susp J) u m) (a b : Sigma J) :
    normalizedCobDifferential21 u st (projectedCobOneBlock21 (k:=k) u [a,b]) =
      normalizedCobEtaLinear21 k u (m [a,b]) +
        koszulSign k (susp J a+1) •
          (projectedCobOneBlock21 (k:=k) u [a] * projectedCobOneBlock21 (k:=k) u [b]) := by
  let c := projectedCobOneBlock21 (k:=k) u [a] * projectedCobOneBlock21 (k:=k) u [b]
  let z := normalizedCobEtaLinear21 k u (m [a,b])
  have hd : degree (susp J) [a]+1-1 = susp J a := by simp [degree]
  have hJ : normalizedBlockMk21 (k:=k) u
      (bareCobOneBlockLinear21 k (letter (m [a,b]))) = z := rfl
  calc
    _ = projectedCobBlockDifferential21 u m [a,b] :=
      differential_projectedBlock21 u st ⟨[a,b],by simp⟩
    _ = z - koszulSign k (susp J a) • c := by
      rw [projectedCobBlockDifferential21,bareCobBlockDifferential21,
        insertionBar_twoLetter21 st.minimal,bareSplit_twoLetter21,map_sub,hJ,projectedCobSplit_read21,hd]
    _ = z + -(koszulSign k (susp J a) • c) := sub_eq_add_neg _ _
    _ = z + (-koszulSign k (susp J a)) • c :=
      congrArg (fun w : NormalizedBlockAlgebra21 k u => z+w) (neg_smul (koszulSign k (susp J a)) c).symm
    _ = _ := congrArg (fun r : k => z+r • c) (BarDesuspension.neg_sign (susp J a))

theorem normalizedCobDifferential_cleanPairCut21 (st : StrictMinimal (susp J) u m) (a b : Sigma J) :
    normalizedCobDifferential21 u st
      (projectedCobOneBlock21 (k:=k) u [a] * projectedCobOneBlock21 (k:=k) u [b]) = 0 := by
  have h (v : Sigma J) : normalizedCobDifferential21 u st (projectedCobOneBlock21 (k:=k) u [v]) = 0 :=
    (differential_projectedBlock21 u st ⟨[v],by simp⟩).trans
      (projectedCobBlockDifferential_singleton21 u m st.minimal v)
  rw [normalizedCobDifferential_leibniz21,h a,h b,zero_mul,mul_zero,zero_add]

theorem normalizedCobPairFirstSeparator21 (st : StrictMinimal (susp J) u m) (a b : Sigma J) :
    normalizedCobDifferential21 u st
        (koszulSign k (susp J a+1) • projectedCobOneBlock21 (k:=k) u [a,b]) -
      (projectedCobOneBlock21 (k:=k) u [a] * projectedCobOneBlock21 (k:=k) u [b]) =
      normalizedCobEtaLinear21 k u (koszulSign k (susp J a+1) • m [a,b]) := by
  have h := BarDesuspension.sign_smul_involutive (k:=k) (susp J a+1)
    (projectedCobOneBlock21 (k:=k) u [a] * projectedCobOneBlock21 (k:=k) u [b])
  rw [map_smul,normalizedCobDifferential_twoLetter21,smul_add,h,map_smul]
  abel

#print axioms normalizedCobDifferential_twoLetter21
#print axioms normalizedCobDifferential_cleanPairCut21
#print axioms normalizedCobPairFirstSeparator21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
