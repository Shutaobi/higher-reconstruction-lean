import HigherReconstruction.PaperJoins.Sec025COSTrueBareCobarTwo
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceNeighborCancel21

/-! The only exceptional summands at the two endpoints of a marked
composable block of any length greater than one. The tail and prefix
carry their true original vertex data. No global unit in the raw algebra. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap

theorem originalCOS_markedEndpointSites21 {k A O : Type} [Field k]
    {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    (W : Objectwise H g u m) {s i j t : O} (a : HomLabel H i j)
    (ps : {w : List A // H.Path s i w}) (rs : {w : List A // H.Path j t w}) :
    let J := fun n : ℤ => {v : A // g v = n-1}
    let e := originalCOSDegreeLabel21 g
    let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
    let x := e a.val
    let zi := e (u i)
    let zj := e (u j)
    let P := ps.val.map e
    let R := rs.val.map e
    let B := bareCobOneBlock21 k (J:=J)
    (bareCobOneBlockLinear21 k (insertAt (susp J) M ([],[zi,x],R)) -
       bareCobSplit21 k [zi] (x::R) = B [zi]*B (x::R) - B (x::R)) ∧
    (bareCobOneBlockLinear21 k (insertAt (susp J) M (P,[x,zj],[])) -
       bareCobSplit21 k (P++[x]) [zj] =
         koszulSign k (degree (susp J) (P++[x])) • (B (P++[x])-B (P++[x])*B [zj])) := by
  classical
  let J := fun n : ℤ => {v : A // g v = n-1}
  let e : A ≃ Sigma J := originalCOSDegreeLabel21 g
  let M : Ops k (Sigma J) := fun v => Finsupp.mapDomain e (m (v.map e.symm))
  let x := e a.val
  let zi := e (u i)
  let zj := e (u j)
  let P := ps.val.map e
  let R := rs.val.map e
  let B := bareCobOneBlock21 k (J:=J)
  change (_ - _ = B [zi]*B (x::R) - B (x::R)) ∧
    (_ - _ = koszulSign k (degree (susp J) (P++[x])) • (B (P++[x])-B (P++[x])*B [zj]))
  constructor
  · have row : M [zi,x] = Finsupp.single x (-1:k) := by
      change Finsupp.mapDomain e (m [u i,a.val]) = _
      have hh := W.lunit a.val
      rw [a.property.1] at hh
      rw [hh,Finsupp.mapDomain_single]
    have ez : koszulSign k (degree (susp J) ([] : List (Sigma J))) = 1 := by
      change koszulSign k 0 = 1
      norm_num [koszulSign]
    have gd : degree (susp J) [zi] + 1 - 1 = -1 := by
      change ((g (u i) + 1 - 1) + 0) + 1 - 1 = -1
      have hz := W.unit_degree i
      omega
    have sg : koszulSign k (degree (susp J) [zi] + 1 - 1) = -1 := by
      rw [gd]
      norm_num [koszulSign]
    rw [cosInsertAt_single_coefficient21 M [] [zi,x] R x (-1) row,
      map_smul,bareCobOneBlockLinear_word21,bareCobSplit21,ez,sg,one_mul]
    change (-1:k) • B (x::R) - (-1:k) • (B [zi] * B (x::R)) = _
    simp only [neg_one_smul]
    abel
  · have row : M [x,zj] = Finsupp.single x (koszulSign k (g a.val)) := by
      change Finsupp.mapDomain e (m [a.val,u j]) = _
      have hh := W.runit a.val
      rw [a.property.2] at hh
      rw [hh,Finsupp.mapDomain_single]
    have gx : degree (susp J) [x] = g a.val := by
      change (g a.val+1-1)+0 = g a.val
      omega
    have hd : degree (susp J) (P++[x]) = degree (susp J) P + g a.val :=
      (degree_append (susp J) P [x]).trans (congrArg (degree (susp J) P + ·) gx)
    have hc : koszulSign k (degree (susp J) P) * koszulSign k (g a.val) =
        koszulSign k (degree (susp J) (P++[x])) := by rw [hd,koszulSign_add]
    have hs : degree (susp J) (P++[x]) + 1 - 1 = degree (susp J) (P++[x]) := by omega
    rw [cosInsertAt_single_coefficient21 M P [x,zj] [] x _ row,map_smul,
      bareCobOneBlockLinear_word21,bareCobSplit21,List.append_nil,hc,hs,smul_sub]

#print axioms originalCOS_markedEndpointSites21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end