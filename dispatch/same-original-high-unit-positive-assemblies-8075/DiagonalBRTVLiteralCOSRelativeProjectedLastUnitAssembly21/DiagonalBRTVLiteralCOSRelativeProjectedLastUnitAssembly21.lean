import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedNonzeroUnitSites21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedUnitEndpoint21
import HigherReconstruction.DiagonalBRTVLiteralCOSFiniteSiteRoster21

/-! Last-occurrence finite roster on the same ordinary relative
projection. The complete last-unit case uses the original right
endpoint and the original signed right unit, with no dg quotient. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeProjectedLastUnit_roster21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m) (i : Slot.{0})
    (l : List (Sigma (relativeRawDegreeIndex21 S))) (a : Sigma (relativeRawDegreeIndex21 S)) :
    let u := relativeRawUnitLetter21 S i
    let w := (l++[a])++[u]++[]
    ((insertionSites w).map (relativeProjectedInsertionAt21 S K m)).sum =
        relativeProjectedInsertionAt21 S K m (l,[a,u],[]) ∧
      ((splits w).map (relativeProjectedSplitAt21 S K)).sum =
        relativeProjectedSplitAt21 S K (l++[a],[u]) := by
  classical
  let u := relativeRawUnitLetter21 S i
  let w := (l++[a])++[u]++[]
  let F := relativeProjectedInsertionAt21 S K m
  let G := relativeProjectedSplitAt21 S K
  have hI : (l,[a,u],[]) ∈ insertionSites w :=
    mem_insertionSites.mpr ⟨by simp [w,List.append_assoc],by simp⟩
  have hS : (l++[a],[u]) ∈ splits w :=
    mem_splits.mpr (by simp only [w,List.append_nil])
  have hIns : ((insertionSites w).map F).sum = F (l,[a,u],[]) := by
    refine (cosSiteSum_eq_roster21 F (insertionSites w) [(l,[a,u],[])]
      (insertionSites_nodup _) (by simp) ?_ ?_).trans ?_
    · intro s hs
      rw [List.mem_singleton.mp hs]
      exact hI
    · rintro ⟨p,c,s⟩ hs hno
      by_contra hnz
      rcases relativeProjectedNonzeroInsertion_neighbor21 S K st i (l++[a]) [] p c s hs hnz with
        ⟨a',r',he,_⟩ | ⟨l',a',he,e⟩
      · simp at he
      · obtain ⟨el,ea⟩ := List.append_inj' he
          (show ([a] : List (Sigma (relativeRawDegreeIndex21 S))).length = [a'].length from rfl)
        have e₁ : a = a' := (List.cons.inj ea).1
        subst l'
        subst a'
        exact hno (List.mem_singleton.mpr e)
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have hSplit : ((splits w).map G).sum = G (l++[a],[u]) := by
    refine (cosSiteSum_eq_roster21 G (splits w) [(l++[a],[u])]
      (splits_nodup _) (by simp) ?_ ?_).trans ?_
    · intro s hs
      rw [List.mem_singleton.mp hs]
      exact hS
    · rintro ⟨p,s⟩ hs hno
      by_contra hnz
      rcases relativeProjectedNonzeroSplit_endpoint21 S K i (l++[a]) [] p s hs hnz with
        ⟨he,_⟩ | ⟨_,q⟩
      · have hn := congrArg List.length he
        simp only [List.length_append,List.length_cons,List.length_nil] at hn
        omega
      · exact hno (List.mem_singleton.mpr q)
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  exact ⟨hIns,hSplit⟩

theorem relativeProjectedLastUnit_d21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    {i j : Slot.{0}} (l : List (Sigma (relativeRawDegreeIndex21 S))) (a : Sigma (relativeRawDegreeIndex21 S))
    (p : S.matrixIncidence.Path j i ((l++[a]).map (relativeRawLabelEquiv21 S).symm)) :
    relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m)
      (bareCobOneBlock21 K ((l++[a])++[relativeRawUnitLetter21 S i]++[]))) = 0 := by
  have h := relativeProjectedLastUnit_roster21 S K st i l a
  rw [relativeProjectedRawD_siteSums21, h.1, h.2]
  exact sub_eq_zero.mpr (relativeProjectedLastUnit_matchesSplit21 S K st l a p)

#print axioms relativeProjectedLastUnit_roster21
#print axioms relativeProjectedLastUnit_d21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
