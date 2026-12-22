import HigherReconstruction.DiagonalBRTVLiteralCOSFiniteSiteRoster21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceNonzeroUnitSites21

/-! A last chosen unit has one insertion and one split, with the same
actual signed right unit row and the same normalized projection. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)
  {m : Ops k (Sigma J)} (st : StrictMinimal (susp J) u m)

include st in
theorem projectedCobBlockDifferential_lastUnit21 (l : List (Sigma J)) (a : Sigma J) :
    projectedCobBlockDifferential21 u m ((l++[a])++[u]++[]) = 0 := by
  classical
  let w := (l++[a])++[u]++[]
  let F := projectedCobInsertionAt21 u m
  let G := projectedCobSplitAt21 (k:=k) u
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
      rcases cosNonzeroInsertion_neighbor21 u st (l++[a]) [] p c s hs hnz with
        ⟨a',r',he,_⟩ | ⟨l',a',he,e⟩
      · simp at he
      · obtain ⟨el,ea⟩ := List.append_inj' he (show ([a] : List (Sigma J)).length = [a'].length from rfl)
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
      rcases cosNonzeroSplit_endpoint21 (k:=k) u (l++[a]) [] p s hs hnz with
        ⟨he,_⟩ | ⟨_,q⟩
      · have hn := congrArg List.length he
        simp only [List.length_append,List.length_cons,List.length_nil] at hn
        omega
      · exact hno (List.mem_singleton.mpr q)
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  change projectedCobBlockDifferential21 u m w = 0
  rw [projectedCobBlockDifferential_siteSums21]
  change ((insertionSites w).map F).sum - ((splits w).map G).sum = 0
  rw [hIns,hSplit]
  exact sub_eq_zero.mpr (cosLastUnitInsertion_eq_split21 u st l a)

#print axioms projectedCobBlockDifferential_lastUnit21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
