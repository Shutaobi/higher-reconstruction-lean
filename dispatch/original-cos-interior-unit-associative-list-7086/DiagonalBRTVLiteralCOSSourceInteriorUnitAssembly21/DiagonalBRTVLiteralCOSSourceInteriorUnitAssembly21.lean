import HigherReconstruction.DiagonalBRTVLiteralCOSFiniteSiteRoster21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceNonzeroUnitSites21

/-! An interior occurrence has two literal different adjacent
insertion sites and no split with nonzero value. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)
  {m : Ops k (Sigma J)} (st : StrictMinimal (susp J) u m)

include st in
theorem projectedCobBlockDifferential_interiorUnit21 (l r : List (Sigma J)) (a b : Sigma J) :
    projectedCobBlockDifferential21 u m ((l++[a])++[u]++(b::r)) = 0 := by
  classical
  let w := (l++[a])++[u]++(b::r)
  let F := projectedCobInsertionAt21 u m
  let G := projectedCobSplitAt21 (k:=k) u
  let A : ThreePieces (Sigma J) := (l,[a,u],b::r)
  let B : ThreePieces (Sigma J) := (l++[a],[u,b],r)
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
    have hn := congrArg (fun q : ThreePieces (Sigma J) => q.1.length) h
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
      rcases cosNonzeroInsertion_neighbor21 u st (l++[a]) (b::r) p c s hs hnz with
        ⟨b',r',he,e⟩ | ⟨l',a',he,e⟩
      · obtain ⟨eb,er⟩ := List.cons.inj he
        subst b'
        subst r'
        exact hno (List.mem_cons_of_mem _ (List.mem_singleton.mpr e))
      · obtain ⟨el,ea⟩ := List.append_inj' he (show ([a] : List (Sigma J)).length = [a'].length from rfl)
        have e₁ : a = a' := (List.cons.inj ea).1
        subst l'
        subst a'
        exact hno (List.mem_cons.mpr (Or.inl e))
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have hSplit : ((splits w).map G).sum = 0 := by
    refine (cosSiteSum_eq_roster21 G (splits w) [] (splits_nodup _) (by simp) (by simp) ?_).trans rfl
    rintro ⟨p,s⟩ hs _
    by_contra hnz
    rcases cosNonzeroSplit_endpoint21 (k:=k) u (l++[a]) (b::r) p s hs hnz with
      ⟨he,_⟩ | ⟨he,_⟩
    · have hn := congrArg List.length he
      simp only [List.length_append,List.length_cons,List.length_nil] at hn
      omega
    · simp at he
  have hCancel : F A + F B = 0 := by
    change (projectedCobOneBlockLinear21 (k:=k) u) (insertAt (susp J) m (l,[a,u],b::r)) +
      (projectedCobOneBlockLinear21 (k:=k) u) (insertAt (susp J) m (l++[a],[u,b],r)) = 0
    rw [← map_add,cosInteriorUnitInsertions_cancel21 st l r a b,map_zero]
  change projectedCobBlockDifferential21 u m w = 0
  rw [projectedCobBlockDifferential_siteSums21]
  change ((insertionSites w).map F).sum - ((splits w).map G).sum = 0
  rw [hIns,hSplit,sub_zero]
  exact hCancel

#print axioms projectedCobBlockDifferential_interiorUnit21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
