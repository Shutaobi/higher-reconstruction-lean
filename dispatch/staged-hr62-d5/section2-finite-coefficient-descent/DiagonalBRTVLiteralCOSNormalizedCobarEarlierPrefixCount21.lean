import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarEarlierPrefixMembership21

/-! The genuine earlier positions of the finite mask, read by the
one-based original prefix length, are the positive starts of the
original prefix. The cardinal is therefore its number of preceding
blocks, with no arbitrary inverse for a cut mask. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
variable {J : ℤ → Type} (u : Sigma J)

def normalizedCobInteriorPosition21 (w : List (Sigma J)) : NormalizedCobInterior21 w ↪ ℕ where
  toFun i := i.val+1
  inj' := by
    intro i j h
    exact Fin.ext (Nat.add_right_cancel h)

theorem normalizedCobEncodedEarlierPrefix_finset21 (L R : List (CleanBlock21 u)) (b v z : CleanBlock21 u)
    (hb : b.val.val = v.val.val++z.val.val) :
    ((normalizedCobEncodedMaskAt21 u (normalizedCobFlatten21 u (L++[b]++R)) (L++[b]++R)).filter
        (fun i => i < normalizedCobRefinementIndex21 u L R b v z hb)).map
        (normalizedCobInteriorPosition21 (normalizedCobFlatten21 u (L++[b]++R))) =
      (normalizedCobBlockStarts21 u (L++[b])).toFinset.erase 0 := by
  ext n
  constructor
  · intro hn
    obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hn
    have h : j.val+1 = n := he
    have hm := (normalizedCobEncodedEarlierPrefix_mem21 u L R b v z hb j).mp hj
    rw [Finset.mem_erase,List.mem_toFinset]
    refine ⟨by omega,?_⟩
    exact h ▸ hm
  · intro hn
    have h0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
    have hm : n ∈ normalizedCobBlockStarts21 u (L++[b]) :=
      List.mem_toFinset.mp (Finset.mem_erase.mp hn).2
    have hlt := normalizedCobBlockStarts_prefix_lt21 u L b v hm
    have hI := normalizedCobFlatten_interiorAtRefinement21 u L R b v.val.val z.val.val hb
      v.val.property z.val.property
    have hj : n-1 < (normalizedCobFlatten21 u (L++[b]++R)).length-1 := by omega
    let j : NormalizedCobInterior21 (normalizedCobFlatten21 u (L++[b]++R)) := ⟨n-1,hj⟩
    have he : j.val+1 = n := Nat.sub_add_cancel (by omega)
    refine Finset.mem_map.mpr ⟨j,(normalizedCobEncodedEarlierPrefix_mem21 u L R b v z hb j).mpr ?_,he⟩
    rw [he]
    exact hm

theorem normalizedCobEncodedEarlierPrefix_card21 (L R : List (CleanBlock21 u)) (b v z : CleanBlock21 u)
    (hb : b.val.val = v.val.val++z.val.val) :
    ((normalizedCobEncodedMaskAt21 u (normalizedCobFlatten21 u (L++[b]++R)) (L++[b]++R)).filter
        (fun i => i < normalizedCobRefinementIndex21 u L R b v z hb)).card = L.length := by
  have h := congrArg Finset.card (normalizedCobEncodedEarlierPrefix_finset21 u L R b v z hb)
  rw [Finset.card_map,normalizedCobBlockStarts_positivePrefixCount21 u L b] at h
  exact h

#print axioms normalizedCobEncodedEarlierPrefix_finset21
#print axioms normalizedCobEncodedEarlierPrefix_card21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
