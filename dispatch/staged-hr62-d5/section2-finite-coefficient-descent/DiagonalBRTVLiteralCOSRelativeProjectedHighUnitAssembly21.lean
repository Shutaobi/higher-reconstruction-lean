import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedFirstUnitAssembly21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedLastUnitAssembly21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedInteriorUnitAssembly21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedOffD21

/-! The high-unit generator only. Choose the actual displayed
occurrence, use the appropriate finite roster for its position, and
use the independent off-block proof when it has no original path.
No other generator of the relative quotient is discharged here. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeProjectedHighUnit_onPath_d21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (i : Slot.{0}) (w : List (Sigma (relativeRawDegreeIndex21 S)))
    (hu : relativeRawUnitLetter21 S i ∈ w) (hn : 2 ≤ w.length)
    {x y : Slot.{0}} (hp : S.matrixIncidence.Path x y (w.map (relativeRawLabelEquiv21 S).symm)) :
    relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m)
      (bareCobOneBlock21 K w)) = 0 := by
  let u := relativeRawUnitLetter21 S i
  let e := (relativeRawLabelEquiv21 S).symm
  have us : S.matrixIncidence.source (e u) = i := by
    simpa only [e,u,relativeRawUnitLetter21,Equiv.symm_apply_apply] using st.unit_src i
  have ut : S.matrixIncidence.target (e u) = i := by
    simpa only [e,u,relativeRawUnitLetter21,Equiv.symm_apply_apply] using st.unit_tgt i
  change u ∈ w at hu
  obtain ⟨l,r,hw⟩ := List.append_of_mem hu
  cases hl : l.reverse with
  | nil =>
    have hnil : l = [] := (List.reverse_reverse l).symm.trans (congrArg List.reverse hl)
    cases r with
    | nil => simp [hw,hnil] at hn
    | cons a r =>
      rw [hw,hnil] at hp ⊢
      have q : S.matrixIncidence.Path x y (e u :: (a::r).map e) := hp
      have htail : S.matrixIncidence.Path i y ((a::r).map e) := by
        cases q with
        | cons hs ht tail =>
          have eq := ht.symm.trans ut
          simpa only [eq] using tail
      exact relativeProjectedFirstUnit_d21 S K st a r htail
  | cons a l' =>
    have hl' : l = l'.reverse++[a] := by
      calc
        l = l.reverse.reverse := (List.reverse_reverse l).symm
        _ = (a::l').reverse := congrArg List.reverse hl
        _ = l'.reverse++[a] := by rw [List.reverse_cons]
    cases r with
    | nil =>
      rw [hw,hl'] at hp ⊢
      have q : S.matrixIncidence.Path x y (((l'.reverse++[a]).map e) ++ [e u]) := by
        simpa [e,u,List.append_assoc] using hp
      obtain ⟨j,hpre,hend⟩ := FiniteTw.Composable.cut (G:=S.matrixIncidence) q
      have hj : j = i := by
        cases hend with
        | cons hs ht tail => exact hs.symm.trans us
      have hpre' : S.matrixIncidence.Path x i ((l'.reverse++[a]).map e) := by
        simpa only [hj] using hpre
      simpa only [List.append_nil] using relativeProjectedLastUnit_d21 S K st l'.reverse a hpre'
    | cons b r =>
      rw [hw,hl'] at hp ⊢
      have q : S.matrixIncidence.Path x y
          (((l'.reverse++[a])++[u]++(b::r)).map e) := by
        simpa [List.append_assoc] using hp
      simpa [List.append_assoc] using
        relativeProjectedInteriorUnit_d21 S K st i l'.reverse r a b q

theorem relativeNormalBlock_highBoundary_memKer21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (i : Slot.{0}) (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (hu : relativeRawUnitLetter21 S i ∈ b.val) (hn : 2 ≤ b.val.length) :
    rawCobDifferential21 (relativeRawOps21 S m) (bareBlock21 K b) ∈
      RingHom.ker (relativeNormalBlockMk21 S K).toRingHom := by
  apply (RingHom.mem_ker _).2
  change relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m) (bareBlock21 K b)) = 0
  have hb : bareCobOneBlock21 K b.val = bareBlock21 K b := by
    rw [bareCobOneBlock21, dif_neg b.property]
  rw [← hb]
  by_cases h : ∃ x y, S.matrixIncidence.Path x y (b.val.map (relativeRawLabelEquiv21 S).symm)
  · obtain ⟨x,y,hp⟩ := h
    exact relativeProjectedHighUnit_onPath_d21 S K st i b.val hu hn hp
  · exact relativeProjected_offBlockRawD21 S K st b.val h

#print axioms relativeProjectedHighUnit_onPath_d21
#print axioms relativeNormalBlock_highBoundary_memKer21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
