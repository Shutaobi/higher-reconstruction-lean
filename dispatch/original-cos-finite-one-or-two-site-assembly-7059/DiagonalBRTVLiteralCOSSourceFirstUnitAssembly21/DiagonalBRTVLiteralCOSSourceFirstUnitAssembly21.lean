import HigherReconstruction.DiagonalBRTVLiteralCOSFiniteSiteRoster21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceNonzeroUnitSites21

/-! A first chosen unit has exactly one possible insertion and split.
The two evaluated finite sums agree in the original source quotient. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)
  {m : Ops k (Sigma J)} (st : StrictMinimal (susp J) u m)

include st in
theorem projectedCobBlockDifferential_firstUnit21 (a : Sigma J) (r : List (Sigma J)) :
    projectedCobBlockDifferential21 u m (u::a::r) = 0 := by
  classical
  let F := projectedCobInsertionAt21 u m
  let G := projectedCobSplitAt21 (k:=k) u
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
      rcases cosNonzeroInsertion_neighbor21 u st [] (a::r) p c s hs hnz with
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
      rcases cosNonzeroSplit_endpoint21 (k:=k) u [] (a::r) p s hs hnz with
        ⟨_,q⟩ | ⟨he,_⟩
      · exact hno (List.mem_singleton.mpr q)
      · simp at he
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [projectedCobBlockDifferential_siteSums21]
  change ((insertionSites (u::a::r)).map F).sum - ((splits (u::a::r)).map G).sum = 0
  rw [hIns,hSplit]
  exact sub_eq_zero.mpr (cosFirstUnitInsertion_eq_split21 u st a r)

#print axioms projectedCobBlockDifferential_firstUnit21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
