import HigherReconstruction.PaperJoins.Sec025COSTrueBareCobarTwo
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarDerivation21

/-! Full true differential of the original marked three-letter block.
The neighbors are genuine arrows at the marked vertex. No one-object
strict-unit assumption and no restriction on other marks is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap

theorem originalCOS_three_mark_signed_raw21 {k A O : Type} [Field k]
    {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    (W : Objectwise H g u m) {i j l : O} (a : HomLabel H i j) (b : HomLabel H j l) :
    let J := fun n : ℤ => {v : A // g v = n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
    let x := e a.val
    let z := e (u j)
    let y := e b.val
    let c := fun L : List (Sigma J) => koszulSign k (degree (susp J) L + 1 - 1)
    rawCobDifferential21 M (bareCobOneBlock21 k [x,z,y]) =
      -(c [x] • (bareCobOneBlock21 k [x] * bareCobOneBlock21 k [z,y]) +
        c [x,z] • (bareCobOneBlock21 k [x,z] * bareCobOneBlock21 k [y])) := by
  classical
  let J := fun n : ℤ => {v : A // g v = n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
  let x := e a.val
  let z := e (u j)
  let y := e b.val
  let c := fun L : List (Sigma J) => koszulSign k (degree (susp J) L + 1 - 1)
  change rawCobDifferential21 M (bareCobOneBlock21 k [x,z,y]) =
    -(c [x] • (bareCobOneBlock21 k [x] * bareCobOneBlock21 k [z,y]) +
      c [x,z] • (bareCobOneBlock21 k [x,z] * bareCobOneBlock21 k [y]))
  have un (s : Sigma J) : M [s] = 0 := by
    change Finsupp.mapDomain e (m [e.symm s]) = 0
    rw [W.minimal.unary,Finsupp.mapDomain_zero]
  have big : M [x,z,y] = 0 := by
    change Finsupp.mapDomain e (m [a.val,u j,b.val]) = 0
    rw [W.vanish _ ⟨j,by simp⟩ (by change (3 : ℕ) ≠ 2; decide),Finsupp.mapDomain_zero]
  have right : M [x,z] = Finsupp.single x (koszulSign k (g a.val)) := by
    change Finsupp.mapDomain e (m [a.val,u j]) = _
    have h := W.runit a.val
    rw [a.property.2] at h
    rw [h,Finsupp.mapDomain_single]
  have left : M [z,y] = Finsupp.single y (-1 : k) := by
    change Finsupp.mapDomain e (m [u j,b.val]) = _
    have h := W.lunit b.val
    rw [b.property.1] at h
    rw [h,Finsupp.mapDomain_single]
  have inactive (L V R : List (Sigma J)) (h : M V = 0) :
      insertAt (susp J) M (L,V,R) = 0 := by
    change koszulSign k (degree (susp J) L) • (word L * letter (M V) * word R) = 0
    rw [h,map_zero,mul_zero,zero_mul,smul_zero]
  have e0 : koszulSign k (degree (susp J) ([] : List (Sigma J))) = 1 := by
    change koszulSign k 0 = 1
    norm_num [koszulSign]
  have gx : degree (susp J) [x] = g a.val := by
    change (g a.val + 1 - 1) + 0 = g a.val
    omega
  have cancel : insertAt (susp J) M ([],[x,z],[y]) +
      insertAt (susp J) M ([x],[z,y],[]) = 0 := by
    change koszulSign k (degree (susp J) []) •
      (word [] * letter (M [x,z]) * word [y]) +
      koszulSign k (degree (susp J) [x]) • (word [x] * letter (M [z,y]) * word []) = 0
    simp only [right,left,letter_single,word_nil,one_mul,mul_one,e0,gx,one_smul,
      neg_one_smul,mul_neg,smul_neg,smul_mul_assoc,add_neg_cancel]
  have sites : insertionSites [x,z,y] = [([],[x],[z,y]),([],[x,z],[y]),([],[x,z,y],[]),
      ([x],[z],[y]),([x],[z,y],[]),([x,z],[y],[])] := rfl
  have ins : insertionBar (susp J) M (word [x,z,y]) = 0 := by
    rw [insertionBar_word,sites]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,inactive [] [x] [z,y] (un x),
      inactive [] [x,z,y] [] big,inactive [x] [z] [y] (un z),inactive [x,z] [y] [] (un y),
      zero_add,add_zero,cancel]
  have rep : bareCobOneBlock21 k [x,z,y] = bareBlock21 k ⟨[x,z,y],by simp⟩ := by
    simp [bareCobOneBlock21]
  rw [rep,rawCobDifferential_block21]
  change bareCobBlockDifferential21 M [x,z,y] = _
  have s : splits [x,z,y] = [([],[x,z,y]),([x],[z,y]),([x,z],[y]),([x,z,y],[])] := rfl
  have nilBlock : bareCobOneBlock21 k ([] : List (Sigma J)) = 0 := by simp [bareCobOneBlock21]
  rw [bareCobBlockDifferential21,ins,map_zero,s]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bareCobSplit21,nilBlock,
    zero_mul,mul_zero,smul_zero,zero_add,add_zero,zero_sub,c]

#print axioms originalCOS_three_mark_signed_raw21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
