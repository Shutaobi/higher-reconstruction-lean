import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedNonzeroUnitSites21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedUnitEndpoint21
import HigherReconstruction.DiagonalBRTVLiteralCOSFiniteSiteRoster21

/-! One complete high-unit case, with the actual finite first-occurrence
roster separated from its endpoint equation. A composable tail carries
the same original marked left vertex, not a global unit. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeProjectedFirstUnit_roster21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m) (i : Slot.{0})
    (a : Sigma (relativeRawDegreeIndex21 S)) (r : List (Sigma (relativeRawDegreeIndex21 S))) :
    let u := relativeRawUnitLetter21 S i
    ((insertionSites (u::a::r)).map (relativeProjectedInsertionAt21 S K m)).sum =
        relativeProjectedInsertionAt21 S K m ([],[u,a],r) ∧
      ((splits (u::a::r)).map (relativeProjectedSplitAt21 S K)).sum =
        relativeProjectedSplitAt21 S K ([u],a::r) := by
  classical
  let u := relativeRawUnitLetter21 S i
  let F := relativeProjectedInsertionAt21 S K m
  let G := relativeProjectedSplitAt21 S K
  have hI : ([],[u,a],r) ∈ insertionSites (u::a::r) :=
    mem_insertionSites.mpr ⟨rfl,by simp⟩
  have hS : ([u],a::r) ∈ splits (u::a::r) := mem_splits.mpr rfl
  have hIns : ((insertionSites (u::a::r)).map F).sum = F ([],[u,a],r) := by
    refine (cosSiteSum_eq_roster21 F (insertionSites (u::a::r)) [([],[u,a],r)]
      (insertionSites_nodup _) (by simp) ?_ ?_).trans ?_
    · intro s hs
      rw [List.mem_singleton.mp hs]
      exact hI
    · rintro ⟨p,c,s⟩ hs hno
      by_contra hnz
      rcases relativeProjectedNonzeroInsertion_neighbor21 S K st i [] (a::r) p c s hs hnz with
        ⟨a',r',he,e⟩ | ⟨l',a',he,_⟩
      · obtain ⟨ea,er⟩ := List.cons.inj he
        subst a'
        subst r'
        exact hno (List.mem_singleton.mpr e)
      · have hn := congrArg List.length he
        simp only [List.length_append,List.length_cons,List.length_nil] at hn
        omega
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have hSplit : ((splits (u::a::r)).map G).sum = G ([u],a::r) := by
    refine (cosSiteSum_eq_roster21 G (splits (u::a::r)) [([u],a::r)]
      (splits_nodup _) (by simp) ?_ ?_).trans ?_
    · intro s hs
      rw [List.mem_singleton.mp hs]
      exact hS
    · rintro ⟨p,s⟩ hs hno
      by_contra hnz
      rcases relativeProjectedNonzeroSplit_endpoint21 S K i [] (a::r) p s hs hnz with
        ⟨_,q⟩ | ⟨he,_⟩
      · exact hno (List.mem_singleton.mpr q)
      · simp at he
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  exact ⟨hIns,hSplit⟩

theorem relativeProjectedFirstUnit_d21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    {i j : Slot.{0}} (a : Sigma (relativeRawDegreeIndex21 S)) (r : List (Sigma (relativeRawDegreeIndex21 S)))
    (p : S.matrixIncidence.Path i j ((a::r).map (relativeRawLabelEquiv21 S).symm)) :
    relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m)
      (bareCobOneBlock21 K (relativeRawUnitLetter21 S i::a::r))) = 0 := by
  have h := relativeProjectedFirstUnit_roster21 S K st i a r
  rw [relativeProjectedRawD_siteSums21, h.1, h.2]
  exact sub_eq_zero.mpr (relativeProjectedFirstUnit_matchesSplit21 S K st a r p)

#print axioms relativeProjectedFirstUnit_roster21
#print axioms relativeProjectedFirstUnit_d21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
