import HigherReconstruction.BarVariation

/-! The two orders of taking nested cuts in the original deconcatenation
have the same triples, including both empty ends. They need not agree
as ordered lists; the comparison is a permutation, not an imposed
coassociativity axiom. -/
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation
variable {A : Type*}

def rawCobTripleSplitLeft21 (w : List A) : List (ThreePieces A) :=
  (splits w).flatMap fun p => (splits p.1).map fun q => (q.1,q.2,p.2)

def rawCobTripleSplitRight21 (w : List A) : List (ThreePieces A) :=
  (splits w).flatMap fun p => (splits p.2).map fun q => (p.1,q.1,q.2)

theorem mem_rawCobTripleSplitLeft21 {w l c r : List A} :
    (l,c,r) ∈ rawCobTripleSplitLeft21 w ↔ (l++c)++r = w := by
  constructor
  · intro h
    obtain ⟨⟨p,s⟩,hp,ht⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨a,b⟩,hab,e⟩ := List.mem_map.mp ht
    change (a,b,s) = (l,c,r) at e
    cases e
    rw [mem_splits.mp hab,mem_splits.mp hp]
  · intro h
    exact List.mem_flatMap.mpr ⟨(l++c,r),mem_splits.mpr h,
      List.mem_map.mpr ⟨(l,c),mem_splits.mpr rfl,rfl⟩⟩

theorem mem_rawCobTripleSplitRight21 {w l c r : List A} :
    (l,c,r) ∈ rawCobTripleSplitRight21 w ↔ (l++c)++r = w := by
  constructor
  · intro h
    obtain ⟨⟨p,s⟩,hp,ht⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨a,b⟩,hab,e⟩ := List.mem_map.mp ht
    change (p,a,b) = (l,c,r) at e
    cases e
    rw [List.append_assoc,mem_splits.mp hab,mem_splits.mp hp]
  · intro h
    have h' : l++(c++r) = w := (List.append_assoc l c r).symm.trans h
    exact List.mem_flatMap.mpr ⟨(l,c++r),mem_splits.mpr h',
      List.mem_map.mpr ⟨(c,r),mem_splits.mpr rfl,rfl⟩⟩

theorem rawCobTripleSplitLeft_nodup21 (w : List A) :
    (rawCobTripleSplitLeft21 w).Nodup := by
  rw [rawCobTripleSplitLeft21,List.nodup_flatMap]
  constructor
  · intro ⟨p,r⟩ _
    exact (splits_nodup p).map fun ⟨l,c⟩ ⟨l',c'⟩ e =>
      Prod.ext (congrArg (fun t : ThreePieces A => t.1) e)
        (congrArg (fun t : ThreePieces A => t.2.1) e)
  · apply (splits_nodup w).imp
    intro ⟨p,r⟩ ⟨p',r'⟩ ne
    apply List.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨⟨l,c⟩,hl,rfl⟩ := List.mem_map.mp ht
    obtain ⟨⟨l',c'⟩,hl',e⟩ := List.mem_map.mp ht'
    change (l',c',r') = (l,c,r) at e
    have ef := congrArg (fun t : ThreePieces A => t.1 ++ t.2.1) e
    have er := congrArg (fun t : ThreePieces A => t.2.2) e
    exact ne (Prod.ext ((mem_splits.mp hl).symm.trans
      (ef.symm.trans (mem_splits.mp hl'))) er.symm)

theorem rawCobTripleSplitRight_nodup21 (w : List A) :
    (rawCobTripleSplitRight21 w).Nodup := by
  rw [rawCobTripleSplitRight21,List.nodup_flatMap]
  constructor
  · intro ⟨l,p⟩ _
    exact (splits_nodup p).map fun ⟨c,r⟩ ⟨c',r'⟩ e =>
      congrArg (fun t : ThreePieces A => t.2) e
  · apply (splits_nodup w).imp
    intro ⟨l,p⟩ ⟨l',p'⟩ ne
    apply List.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨⟨c,r⟩,hl,rfl⟩ := List.mem_map.mp ht
    obtain ⟨⟨c',r'⟩,hl',e⟩ := List.mem_map.mp ht'
    change (l',c',r') = (l,c,r) at e
    have el := congrArg (fun t : ThreePieces A => t.1) e
    have es := congrArg (fun t : ThreePieces A => t.2.1 ++ t.2.2) e
    exact ne (Prod.ext el.symm ((mem_splits.mp hl).symm.trans
      (es.symm.trans (mem_splits.mp hl'))))

theorem rawCobTripleSplit_perm21 (w : List A) :
    (rawCobTripleSplitLeft21 w).Perm (rawCobTripleSplitRight21 w) := by
  apply (List.perm_ext_iff_of_nodup (rawCobTripleSplitLeft_nodup21 w)
    (rawCobTripleSplitRight_nodup21 w)).mpr
  intro ⟨l,c,r⟩
  rw [mem_rawCobTripleSplitLeft21,mem_rawCobTripleSplitRight21]

#print axioms mem_rawCobTripleSplitLeft21
#print axioms mem_rawCobTripleSplitRight21
#print axioms rawCobTripleSplitLeft_nodup21
#print axioms rawCobTripleSplitRight_nodup21
#print axioms rawCobTripleSplit_perm21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
