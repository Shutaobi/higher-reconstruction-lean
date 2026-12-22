import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedNonzeroUnitSites21
import HigherReconstruction.DiagonalBRTVLiteralCOSFiniteSiteRoster21
import HigherReconstruction.LQProof

/-! At the chosen interior occurrence there are exactly two possible
surviving insertion sites and no split. Their neighboring slot
conditions are derived from the very same original composable word. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeProjectedInteriorUnit_roster21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m) (i : Slot.{0})
    (l r : List (Sigma (relativeRawDegreeIndex21 S))) (a b : Sigma (relativeRawDegreeIndex21 S)) :
    let u := relativeRawUnitLetter21 S i
    let w := (l++[a])++[u]++(b::r)
    ((insertionSites w).map (relativeProjectedInsertionAt21 S K m)).sum =
        relativeProjectedInsertionAt21 S K m (l,[a,u],b::r) +
          relativeProjectedInsertionAt21 S K m (l++[a],[u,b],r) ∧
      ((splits w).map (relativeProjectedSplitAt21 S K)).sum = 0 := by
  classical
  let u := relativeRawUnitLetter21 S i
  let w := (l++[a])++[u]++(b::r)
  let F := relativeProjectedInsertionAt21 S K m
  let G := relativeProjectedSplitAt21 S K
  let A : ThreePieces (Sigma (relativeRawDegreeIndex21 S)) := (l,[a,u],b::r)
  let B : ThreePieces (Sigma (relativeRawDegreeIndex21 S)) := (l++[a],[u,b],r)
  have hA : A ∈ insertionSites w := by
    change (l,[a,u],b::r) ∈ insertionSites w
    refine mem_insertionSites.mpr ⟨?_,by simp⟩
    simp only [w,List.append_assoc]
    rfl
  have hB : B ∈ insertionSites w := by
    change (l++[a],[u,b],r) ∈ insertionSites w
    refine mem_insertionSites.mpr ⟨?_,by simp⟩
    simp only [w,List.append_assoc]
    rfl
  have hAB : A ≠ B := by
    intro h
    have hn := congrArg (fun q : ThreePieces (Sigma (relativeRawDegreeIndex21 S)) => q.1.length) h
    change l.length = (l++[a]).length at hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hn
    omega
  have hIns : ((insertionSites w).map F).sum = F A + F B := by
    refine (cosSiteSum_eq_roster21 F (insertionSites w) [A,B]
      (insertionSites_nodup _) (by simp [hAB]) ?_ ?_).trans ?_
    · intro s hs
      rcases List.mem_cons.mp hs with e | e
      · rw [e]
        exact hA
      · rw [List.mem_singleton.mp e]
        exact hB
    · rintro ⟨p,c,s⟩ hs hno
      by_contra hnz
      rcases relativeProjectedNonzeroInsertion_neighbor21 S K st i (l++[a]) (b::r) p c s hs hnz with
        ⟨b',r',he,e⟩ | ⟨l',a',he,e⟩
      · obtain ⟨eb,er⟩ := List.cons.inj he
        subst b'
        subst r'
        exact hno (List.mem_cons_of_mem _ (List.mem_singleton.mpr e))
      · obtain ⟨el,ea⟩ := List.append_inj' he
          (show ([a] : List (Sigma (relativeRawDegreeIndex21 S))).length = [a'].length from rfl)
        have e₁ : a = a' := (List.cons.inj ea).1
        subst l'
        subst a'
        exact hno (List.mem_cons.mpr (Or.inl e))
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have hSplit : ((splits w).map G).sum = 0 := by
    refine (cosSiteSum_eq_roster21 G (splits w) [] (splits_nodup _) (by simp) (by simp) ?_).trans rfl
    rintro ⟨p,s⟩ hs _
    by_contra hnz
    rcases relativeProjectedNonzeroSplit_endpoint21 S K i (l++[a]) (b::r) p s hs hnz with
      ⟨he,_⟩ | ⟨he,_⟩
    · have hn := congrArg List.length he
      simp only [List.length_append,List.length_cons,List.length_nil] at hn
      omega
    · simp at he
  exact ⟨hIns,hSplit⟩

theorem relativeInteriorUnit_neighborSlots21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (i : Slot.{0}) {x y : Slot.{0}} (l r : List (Sigma (relativeRawDegreeIndex21 S)))
    (a b : Sigma (relativeRawDegreeIndex21 S))
    (p : S.matrixIncidence.Path x y
      (((l++[a])++[relativeRawUnitLetter21 S i]++(b::r)).map (relativeRawLabelEquiv21 S).symm)) :
    S.matrixIncidence.target ((relativeRawLabelEquiv21 S).symm a) = i ∧
      S.matrixIncidence.source ((relativeRawLabelEquiv21 S).symm b) = i := by
  let e := (relativeRawLabelEquiv21 S).symm
  let u := relativeRawUnitLetter21 S i
  have q : S.matrixIncidence.Path x y (l.map e ++ (e a :: e u :: e b :: r.map e)) := by
    simpa only [e,u,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append] using p
  obtain ⟨v,_,pt⟩ := FiniteTw.Composable.cut (G:=S.matrixIncidence) q
  have us : S.matrixIncidence.source (e u) = i := by
    simpa only [e,u,relativeRawUnitLetter21,Equiv.symm_apply_apply] using st.unit_src i
  have ut : S.matrixIncidence.target (e u) = i := by
    simpa only [e,u,relativeRawUnitLetter21,Equiv.symm_apply_apply] using st.unit_tgt i
  cases pt with
  | cons _ ha t =>
    cases t with
    | cons hs ht z =>
      cases z with
      | cons hb _ _ => exact ⟨ha.trans (hs.symm.trans us), hb.trans (ht.symm.trans ut)⟩

theorem relativeProjectedInteriorUnit_d21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (i : Slot.{0}) {x y : Slot.{0}} (l r : List (Sigma (relativeRawDegreeIndex21 S)))
    (a b : Sigma (relativeRawDegreeIndex21 S))
    (p : S.matrixIncidence.Path x y
      (((l++[a])++[relativeRawUnitLetter21 S i]++(b::r)).map (relativeRawLabelEquiv21 S).symm)) :
    relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m)
      (bareCobOneBlock21 K ((l++[a])++[relativeRawUnitLetter21 S i]++(b::r)))) = 0 := by
  have h := relativeProjectedInteriorUnit_roster21 S K st i l r a b
  have hs := relativeInteriorUnit_neighborSlots21 S K st i l r a b p
  rw [relativeProjectedRawD_siteSums21, h.1, h.2, sub_zero]
  unfold relativeProjectedInsertionAt21
  rw [← map_add, ← map_add, relativeRawInteriorUnitCancel21 S st i l r a b hs.1 hs.2,
    map_zero, map_zero]

#print axioms relativeProjectedInteriorUnit_roster21
#print axioms relativeInteriorUnit_neighborSlots21
#print axioms relativeProjectedInteriorUnit_d21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
