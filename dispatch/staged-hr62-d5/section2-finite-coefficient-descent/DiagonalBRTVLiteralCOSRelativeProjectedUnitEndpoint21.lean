import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawHighUnitSites21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedSiteSums21
import HigherReconstruction.LQProof

/-! The first and last unit insertion/split match on the same original
path. The vertex acts on its own endpoint block only; no use of the
global identity or differential stability of absorption is made. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeProjectedFirstUnit_matchesSplit21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    {i j : Slot.{0}} (a : Sigma (relativeRawDegreeIndex21 S))
    (r : List (Sigma (relativeRawDegreeIndex21 S)))
    (p : S.matrixIncidence.Path i j ((a::r).map (relativeRawLabelEquiv21 S).symm)) :
    let u := relativeRawUnitLetter21 S i
    relativeProjectedInsertionAt21 S K m ([],[u,a],r) =
      relativeProjectedSplitAt21 S K ([u],a::r) := by
  dsimp only
  let u := relativeRawUnitLetter21 S i
  have ha : S.matrixIncidence.source ((relativeRawLabelEquiv21 S).symm a) = i := by
    have q : S.matrixIncidence.Path i j
        ((relativeRawLabelEquiv21 S).symm a :: r.map (relativeRawLabelEquiv21 S).symm) := p
    cases q with
    | cons hi hj tail => exact hi
  have hu : degree (susp (relativeRawDegreeIndex21 S)) [u] + 1 - 1 = -1 := by
    simp [degree, u, relativeRawUnit_degree21 S st i]
  have hp : relativeProjectedJ21 S K [u] * relativeProjectedJ21 S K (a::r) =
      relativeProjectedJ21 S K (a::r) := relativeProjectedJ_left21 S K p
  rw [relativeProjectedInsertionAt_single21 S K m [] [u,a] r a (-1)
    (relativeRawOps_leftUnitAt21 S st i a ha),
    relativeProjectedSplitAt_read21, hp, hu]
  change (koszulSign K 0 * (-1)) • relativeProjectedJ21 S K (a::r) =
    koszulSign K (-1) • relativeProjectedJ21 S K (a::r)
  rw [BarDesuspension.sign_zero, BarDesuspension.sign_neg_one, one_mul]

theorem relativeProjectedLastUnit_matchesSplit21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    {i j : Slot.{0}} (l : List (Sigma (relativeRawDegreeIndex21 S)))
    (a : Sigma (relativeRawDegreeIndex21 S))
    (p : S.matrixIncidence.Path j i ((l++[a]).map (relativeRawLabelEquiv21 S).symm)) :
    let u := relativeRawUnitLetter21 S i
    relativeProjectedInsertionAt21 S K m (l,[a,u],[]) =
      relativeProjectedSplitAt21 S K (l++[a],[u]) := by
  dsimp only
  let u := relativeRawUnitLetter21 S i
  let g := susp (relativeRawDegreeIndex21 S)
  have q : S.matrixIncidence.Path j i
      (l.map (relativeRawLabelEquiv21 S).symm ++ [(relativeRawLabelEquiv21 S).symm a]) := by
    simpa only [List.map_append, List.map_cons, List.map_nil] using p
  obtain ⟨v,_,qa⟩ := FiniteTw.Composable.cut (G:=S.matrixIncidence) q
  have ha : S.matrixIncidence.target ((relativeRawLabelEquiv21 S).symm a) = i := by
    cases qa with
    | cons hs ht tail =>
      cases tail
      exact ht
  have ea : degree g [a] = g a := by simp [degree]
  have hd : degree g (l++[a]) + 1 - 1 = degree g l + g a := by
    rw [degree_append, ea]
    omega
  have hp : relativeProjectedJ21 S K (l++[a]) * relativeProjectedJ21 S K [u] =
      relativeProjectedJ21 S K (l++[a]) := relativeProjectedJ_right21 S K p
  rw [relativeProjectedInsertionAt_single21 S K m l [a,u] [] a _
    (relativeRawOps_rightUnitAt21 S st i a ha),
    relativeProjectedSplitAt_read21, hp, hd, koszulSign_add, List.append_nil]

#print axioms relativeProjectedFirstUnit_matchesSplit21
#print axioms relativeProjectedLastUnit_matchesSplit21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
