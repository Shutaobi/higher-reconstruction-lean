import HigherReconstruction.HHBarDG

/-!
# §4: adding the terminal suspended letter to a dg bar word

Partition the actual list of all insertions into inherited sites and
sites touching the new letter. In the dg case only unary and binary sites
in the second part survive.
-/

namespace HigherReconstruction.HHBarMap

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension

variable {k A R Q : Type*} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  {M : Model k A R} (P : DGSide M Q)

def extendSite (a : A) (p : ThreePieces A) : ThreePieces A := (p.1,p.2.1,p.2.2++[a])

def lastSite (a : A) (p : List A × List A) : ThreePieces A := (p.1,p.2++[a],[])

theorem sites_append_perm (w : List A) (a : A) :
    (insertionSites (w++[a])).Perm
      ((insertionSites w).map (extendSite a) ++ (splits w).map (lastSite a)) := by
  have inj₁ : Function.Injective (extendSite a) := by
    rintro ⟨l,m,r⟩ ⟨l',m',r'⟩ h
    simpa [extendSite] using h
  have inj₂ : Function.Injective (lastSite a) := by
    rintro ⟨l,m⟩ ⟨l',m'⟩ h
    simpa [lastSite] using h
  have nd : ((insertionSites w).map (extendSite a) ++ (splits w).map (lastSite a)).Nodup := by
    refine List.nodup_append.mpr ⟨(insertionSites_nodup w).map inj₁,(splits_nodup w).map inj₂,?_⟩
    intro p hp q hq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hq
    simp [extendSite,lastSite]
  apply (List.perm_ext_iff_of_nodup (insertionSites_nodup _) nd).mpr
  intro ⟨l,m,r⟩
  rw [mem_insertionSites,List.mem_append]
  constructor
  · rintro ⟨e,ne⟩
    cases r using List.reverseRecOn with
    | nil =>
      cases m using List.reverseRecOn with
      | nil => contradiction
      | append_singleton m b =>
        rw [List.append_nil, ← List.append_assoc] at e
        have e' := congrArg List.reverse e
        simp only [List.reverse_concat, List.cons.injEq, List.reverse_inj] at e'
        obtain ⟨rfl,eq⟩ := e'
        exact .inr (List.mem_map.mpr ⟨(l,m),mem_splits.mpr eq,rfl⟩)
    | append_singleton r b =>
      rw [← List.append_assoc] at e
      have e' := congrArg List.reverse e
      simp only [List.reverse_concat, List.cons.injEq, List.reverse_inj] at e'
      obtain ⟨rfl,eq⟩ := e'
      exact .inl (List.mem_map.mpr ⟨(l,m,r),mem_insertionSites.mpr ⟨eq,ne⟩,rfl⟩)
  · rintro (h|h)
    · obtain ⟨⟨l,m,r⟩,hm,eq⟩ := List.mem_map.mp h
      cases eq
      obtain ⟨e,ne⟩ := mem_insertionSites.mp hm
      exact ⟨by rw [← List.append_assoc,e],ne⟩
    · obtain ⟨⟨l,m⟩,hm,eq⟩ := List.mem_map.mp h
      cases eq
      exact ⟨by rw [List.append_nil,← List.append_assoc,mem_splits.mp hm],by simp⟩

theorem b_append_sum (M : Model k A R) (w : List A) (a : A) :
    M.b (word (w++[a])) =
      M.b (word w) * word [a] +
      ((splits w).map (fun p => koszulSign k (degree M.g p.1) •
          (word p.1 * letter (M.m (p.2++[a]))))).sum := by
  change M.b (word (w++[a])) = BarMarked.rightMul (word [a]) (M.b (word w)) + _
  rw [Model.b,insertionBar_word,insertionBar_word,
    ((sites_append_perm w a).map (insertAt M.g M.m)).sum_eq,
    List.map_append,List.sum_append,map_list_sum,List.map_map,List.map_map,List.map_map]
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨l,m,r⟩ _
    simp only [Function.comp_apply,insertAt,extendSite,rightMul_apply,
      word_append,smul_mul_assoc,mul_assoc]
  · apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨l,m⟩ _
    simp only [Function.comp_apply,insertAt,lastSite,word_nil,mul_one]

include P in
theorem b_append_raw (l : List A) (b a : A) :
    M.b (word ((l++[b])++[a])) =
      M.b (word (l++[b])) * word [a] +
      (koszulSign k (degree M.g l) • (word l * letter (M.m [b,a])) +
       koszulSign k (degree M.g (l++[b])) • (word (l++[b]) * letter (M.m [a]))) := by
  rw [b_append_sum, splits_concat,List.map_append,List.sum_append,
    List.map_map,List.map_map]
  have z : ((skipFinal l).map (fun p =>
      koszulSign k (degree M.g p.1) •
      (word p.1 * letter (M.m ((p.2++[b])++[a]))))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨⟨u,v⟩,hv,rfl⟩ := List.mem_map.mp hx
    have hn := skipFinal_nonempty hv
    have hlen : 3 ≤ ((v++[b])++[a]).length := by cases v <;> simp_all
    simp only [P.higher _ hlen,map_zero,mul_zero,smul_zero]
  simp only [Function.comp_def]
  rw [z,zero_add]
  simp [splits,degree]

theorem b_append_dg (l : List A) (b a : A) :
    M.b (word ((l++[b])++[a])) =
      M.b (word (l++[b])) * word [a] +
      koszulSign k (degree M.g (l++[b])) •
        (word l * letter (P.unsuspend.symm (P.unsuspend (Finsupp.single b 1) *
                        P.unsuspend (Finsupp.single a 1))) -
         word (l++[b]) * letter (P.unsuspend.symm (P.dQ (P.unsuspend (Finsupp.single a 1))))) := by
  have h : M.m [b,a] = koszulSign k (M.g b) •
       P.unsuspend.symm (P.unsuspend (Finsupp.single b 1) * P.unsuspend (Finsupp.single a 1)) := by
    apply P.unsuspend.injective
    rw [P.binary,map_smul,P.unsuspend.apply_symm_apply]
  rw [b_append_raw P,h,map_smul,mul_smul_comm,smul_smul,← koszulSign_add,
    P.dQ_apply,Model.d₁,unary_single,map_neg,P.unsuspend.symm_apply_apply,map_neg,
    mul_neg,sub_neg_eq_add,smul_add,degree_append]
  simp [degree]

#print axioms b_append_dg

end HigherReconstruction.HHBarMap

