import HigherReconstruction.HHBarQuotient
import HigherReconstruction.BarDesuspension

/-!
# §4: cutting the bar differential at a marked suspended unit

The formulas hold on the entire tensor coalgebra, not just modulo
degenerate words. No vanishing of the unary differential is needed.
-/

namespace HigherReconstruction.HHBarMap.Normalization
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open scoped TensorProduct

variable {k A R V : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V] (M : Model k A R) (D : Actions k R V)


def firstSite (a : A) (p : List A × List A) : ThreePieces A := ([],a::p.1,p.2)
def shiftedSite (a : A) (p : ThreePieces A) : ThreePieces A := (a::p.1,p.2.1,p.2.2)

theorem sites_cons (a : A) (w : List A) :
    (insertionSites (a::w)).Perm
      ((splits w).map (firstSite a) ++ (insertionSites w).map (shiftedSite a)) := by
  have inj₁ : Function.Injective (firstSite a) := by
    rintro ⟨l,r⟩ ⟨l',r'⟩ h
    simpa [firstSite] using h
  have inj₂ : Function.Injective (shiftedSite a) := by
    rintro ⟨l,m,r⟩ ⟨l',m',r'⟩ h
    simpa [shiftedSite] using h
  have nd : ((splits w).map (firstSite a) ++ (insertionSites w).map (shiftedSite a)).Nodup := by
    refine List.nodup_append.mpr ⟨(splits_nodup w).map inj₁,(insertionSites_nodup w).map inj₂,?_⟩
    intro p hp q hq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hq
    simp [shiftedSite,firstSite]
  apply (List.perm_ext_iff_of_nodup (insertionSites_nodup _) nd).mpr
  intro ⟨l,m,r⟩
  rw [mem_insertionSites,List.mem_append]
  constructor
  · rintro ⟨e,ne⟩
    cases l with
    | nil =>
      cases m with
      | nil => contradiction
      | cons b z =>
        obtain ⟨rfl,e'⟩ := List.cons.inj e
        exact .inl (List.mem_map.mpr ⟨(z,r),mem_splits.mpr e',rfl⟩)
    | cons b l =>
      obtain ⟨rfl,e'⟩ := List.cons.inj e
      exact .inr (List.mem_map.mpr ⟨(l,m,r),mem_insertionSites.mpr ⟨e',ne⟩,rfl⟩)
  · rintro (h|h)
    · obtain ⟨⟨l,r⟩,hm,eq⟩ := List.mem_map.mp h
      cases eq
      exact ⟨congrArg (List.cons a) (mem_splits.mp hm),List.cons_ne_nil _ _⟩
    · obtain ⟨⟨l,m,r⟩,hm,eq⟩ := List.mem_map.mp h
      cases eq
      obtain ⟨e,ne⟩ := mem_insertionSites.mp hm
      exact ⟨congrArg (List.cons a) e,ne⟩

noncomputable def front (p w : List A) : Words k A :=
  ((splits w).map (fun x => letter (M.m (p ++ x.1)) * word x.2)).sum

theorem front_cons (p : List A) (a : A) (w : List A) :
    front M p (a::w) = letter (M.m p) * word (a::w) + front M (p++[a]) w := by
  simp only [front,splits,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,List.append_nil,
    List.append_assoc,List.singleton_append]

theorem front_nil (p : List A) : front M p [] = letter (M.m p) := by
  simp [front,splits,word_nil]

private theorem sum_scalar {I : Type*} (l : List I) (f : I → V) (c : k) :
    c • (l.map f).sum = (l.map (fun i => c • f i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,smul_add,ih]

theorem b_cons (a : A) (w : List A) :
    M.b (word (a::w)) = front M [a] w +
      koszulSign k (M.g a) • (word [a] * M.b (word w)) := by
  change M.b (word (a::w)) = front M [a] w + koszulSign k (M.g a) •
    (BarMarked.leftMul (word [a]) (M.b (word w)))
  rw [Model.b,insertionBar_word,insertionBar_word,
    ((sites_cons a w).map (insertAt M.g M.m)).sum_eq,
    List.map_append,List.sum_append,map_list_sum,List.map_map,List.map_map,List.map_map,
    sum_scalar]
  congr 1
  · unfold front
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨l,r⟩ _
    simp only [Function.comp_apply,insertAt,firstSite,word_nil,one_mul,
      List.singleton_append,show degree M.g [] = 0 by rfl,sign_zero,one_smul]
  · apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨l,m,r⟩ _
    simp only [Function.comp_apply,insertAt,shiftedSite,leftMul_apply,
      show a::l = [a]++l by rfl,word_append,degree_append,koszulSign_add,
      mul_smul_comm,mul_assoc,smul_smul]
    simp [degree]

theorem front_kill (p w : List A) (hu : M.u ∈ p) (hn : 3 ≤ p.length) : front M p w = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨⟨l,r⟩,_,rfl⟩ := List.mem_map.mp hx
  dsimp only
  rw [M.unitHigher _ (List.mem_append_left _ hu) (by simp; omega),map_zero,zero_mul]

theorem front_two (p w : List A) (hu : M.u ∈ p) (hn : 2 ≤ p.length) :
    front M p w = letter (M.m p) * word w := by
  cases w with
  | nil => simp [front_nil,word_nil]
  | cons a w =>
    rw [front_cons,front_kill M _ _ (List.mem_append_left _ hu) (by simp; omega),add_zero]

theorem front_unit (r : List A) :
    front M [M.u] r = if r.isEmpty then 0 else -word r := by
  cases r with
  | nil => simp [front_nil,M.unitUnary]
  | cons a r =>
    rw [front_cons,M.unitUnary,map_zero,zero_mul,zero_add,front_two M _ _ (by simp) (by simp)]
    rw [List.singleton_append,M.unitLeft,map_neg,letter_single,one_smul,neg_mul,← word_append]
    rfl

theorem front_mark_long (p l r : List A) (hp : 2 ≤ p.length) :
    front M p (l++M.u::r) = front M p l * word (M.u::r) := by
  induction l generalizing p with
  | nil =>
    rw [List.nil_append,front_cons,front_kill M _ _ (by simp) (by simp; omega),add_zero,front_nil]
  | cons a l ih =>
    rw [List.cons_append,front_cons,front_cons,ih _ (by simp; omega),add_mul,mul_assoc,← word_append]
    rfl

theorem front_mark (a : A) (l r : List A) :
    front M [a] (l++M.u::r) = front M [a] l * word (M.u::r) +
      (if l.isEmpty then koszulSign k (M.g a) • word (a::r) else 0) := by
  cases l with
  | nil =>
    rw [List.nil_append,front_cons,front_two M _ _ (by simp) (by simp),front_nil,
      List.singleton_append,M.unitRight,map_smul,letter_single,one_smul,smul_mul_assoc,← word_append]
    rfl
  | cons b l =>
    rw [List.cons_append,front_cons,front_cons,front_mark_long M _ _ _ (by simp),add_mul,
      mul_assoc,← word_append,if_neg (by simp),add_zero]
    rfl


theorem b_nil : M.b (word []) = 0 := by
  rw [Model.b,insertionBar_word]
  simp [insertionSites,splits]

theorem word_cons (a : A) (l : List A) :
    word (k:=k) (a::l) = word [a] * word l := word_append [a] l

theorem b_mark (l r : List A) :
    M.b (word (l++M.u::r)) = M.b (word l) * word (M.u::r) +
      koszulSign k (degree M.g l) • (word l * M.b (word (M.u::r))) +
      (if l.isEmpty then 0 else koszulSign k (degree M.g l) • word (l++r)) := by
  induction l with
  | nil => rw [b_nil]; simp [word_nil,degree,sign_zero]
  | cons a l ih =>
    rw [List.cons_append,b_cons,front_mark,ih,b_cons M a l,List.cons_append,
      word_cons a l,word_cons a (l++r)]
    have hg : degree M.g (a::l) = M.g a + degree M.g l := rfl
    rw [hg,koszulSign_add,if_neg (show ¬(a::l).isEmpty = true by simp)]
    by_cases h : l.isEmpty = true
    · rw [if_pos h,if_pos h]
      have e : l = [] := by simpa using h
      subst l
      rw [List.nil_append,show degree M.g [] = 0 by rfl,sign_zero,mul_one,word_cons a r]
      simp only [mul_add,mul_zero,add_mul,smul_add,smul_zero,mul_smul_comm,
        smul_mul_assoc,smul_smul,mul_assoc,mul_one]
      abel
    · rw [if_neg h,if_neg h]
      simp only [mul_add,add_mul,smul_add,mul_smul_comm,
        smul_mul_assoc,smul_smul,mul_assoc]
      abel

#print axioms b_mark
end HigherReconstruction.HHBarMap.Normalization

