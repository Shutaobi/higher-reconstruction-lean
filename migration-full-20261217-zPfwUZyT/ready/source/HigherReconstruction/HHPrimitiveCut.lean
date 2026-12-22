import HigherReconstruction.HHPrimitiveProjection

/-!
# §4: reindexing the ordinary cutoff on letters and words

The alphabet at level q consists of retained letters, including the
unit for q ≤ −1. Its inclusion and projection are honest normalized
unary Taylor arrays, expanded to the two diagonal maps.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}

namespace Cut
variable (g : A → ℤ) (q : ℤ)

abbrev Index (g : A → ℤ) (q : ℤ) := {a : A // q ≤ g a}
def grade (a : Index g q) := g a.val

def clip (k : Type u) [Field k] (g : A → ℤ) (q : ℤ) : Letters k A →ₗ[k] Letters k (Index g q) :=
  Finsupp.lsubtypeDomain {a | q ≤ g a}

def raw (k : Type u) [Field k] (g : A → ℤ) (q : ℤ) : Letters k (Index g q) →ₗ[k] Letters k A :=
  Finsupp.lmapDomain k k Subtype.val

theorem clip_eval (x : Letters k A) (a : Index g q) : clip k g q x a = x a.val := rfl

theorem raw_single (a : Index g q) (r : k) :
    raw k g q (Finsupp.single a r) = Finsupp.single a.val r := by
  rw [raw,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]

theorem clip_single (a : A) (ha : q ≤ g a) (r : k) :
    clip k g q (Finsupp.single a r) = Finsupp.single ⟨a,ha⟩ r := by
  classical
  ext b
  rw [clip_eval,Finsupp.single_apply,Finsupp.single_apply]
  simp only [Subtype.ext_iff]

theorem clip_kill (a : A) (ha : g a < q) (r : k) :
    clip k g q (Finsupp.single a r) = 0 := by
  ext b
  rw [clip_eval,Finsupp.single_eq_of_ne (show b.val ≠ a from fun e =>
    (not_le.mpr ha) (e ▸ b.property)),Finsupp.zero_apply]

theorem clip_raw : (clip k g q).comp (raw k g q) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro a r
  rw [LinearMap.comp_apply,raw_single,clip_single _ _ _ a.property,LinearMap.id_apply]

theorem raw_clip : (raw k g q).comp (clip k g q) = letterCut g q := by
  apply Finsupp.lhom_ext
  intro a r
  rw [LinearMap.comp_apply]
  by_cases h : q ≤ g a
  · rw [clip_single _ _ _ h,raw_single,letterCut_fixed _ _ _ (fun b hb => by
      obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single b a r).mp hb
      exact h)]
  · rw [clip_kill _ _ _ (lt_of_not_ge h),map_zero,letterCut_killed _ _ _ (fun b hb => by
      obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single b a r).mp hb
      exact lt_of_not_ge h)]

def straight (u : Letters k A →ₗ[k] Letters k B) : Arrays k A B
  | [a] => u (Finsupp.single a 1)
  | _ => 0

theorem straight_expand (u : Letters k A →ₗ[k] Letters k B) :
    expand (straight u) = (diagonal u).toLinearMap := by
  apply ext_word
  intro w
  rw [expand_word,cuts,List.map_cons,List.sum_cons,AlgHom.toLinearMap_apply,diagonal_word]
  have eq : ((atoms w).map (letter ∘ straight u)).prod =
      (w.map fun a => letter (u (Finsupp.single a 1))).prod := by
    simp [atoms,List.map_map,Function.comp_def,straight]
  rw [eq,add_eq_left]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  have h : ∃ l ∈ p, l.length ≠ 1 := by
    by_contra! he
    have e : p.flatten.length = p.length := by
      clear hx hp
      induction p with
      | nil => rfl
      | cons l p ih =>
        rw [List.flatten_cons,List.length_append,he l List.mem_cons_self,ih
          (fun b hb => he b (List.mem_cons_of_mem _ hb)),List.length_cons,add_comm]
    have t := (cut_blocks (show p ∈ cuts w from List.mem_cons_of_mem _ hp)).1
    rw [t] at e
    exact (otherCuts_short hp).ne e.symm
  obtain ⟨l,hl,ne⟩ := h
  apply List.prod_eq_zero
  refine List.mem_map.mpr ⟨l,hl,?_⟩
  simp only [Function.comp_apply]
  match l with
  | [] => exact map_zero _
  | [_] => exact (ne rfl).elim
  | _ :: _ :: _ => exact map_zero _

theorem straight_grade {h : B → ℤ} (u : Letters k A →ₗ[k] Letters k B)
    (wt : ∀ a, ∀ b ∈ (u (Finsupp.single a 1)).support, h b = g a) :
    Graded g h (straight u) := by
  intro w hw b hb
  match w with
  | [] => exact (hw rfl).elim
  | [a] => simpa only [degree,List.map_singleton,List.sum_singleton] using wt a b hb
  | _ :: _ :: _ => simp [straight] at hb

theorem straight_strict {a : A} {b : B} (u : Letters k A →ₗ[k] Letters k B)
    (h : u (Finsupp.single a 1) = Finsupp.single b 1) : Strict a b (straight u) := by
  refine ⟨h,?_⟩
  intro w hw hn
  match w with
  | [] => rfl
  | [x] => simp at *
  | _ :: _ :: _ => rfl

def down (k : Type u) [Field k] (g : A → ℤ) (q : ℤ) := straight (clip k g q)
def up (k : Type u) [Field k] (g : A → ℤ) (q : ℤ) := straight (raw k g q)

theorem down_grade : Graded g (grade g q) (down k g q) := by
  apply straight_grade
  intro a b hb
  have hn := Finsupp.mem_support_iff.mp hb
  rw [clip_eval] at hn
  have hit : b.val ∈ (Finsupp.single a (1:k)).support := Finsupp.mem_support_iff.mpr hn
  exact congrArg g ((Finsupp.mem_support_single b.val a (1:k)).mp hit).1

theorem up_grade : Graded (grade g q) g (up k g q) := by
  apply straight_grade
  intro a b hb
  rw [raw_single] at hb
  exact congrArg g ((Finsupp.mem_support_single b a.val (1:k)).mp hb).1

theorem down_up : (expand (down k g q)).comp (expand (up k g q)) = LinearMap.id := by
  rw [down,up,straight_expand,straight_expand]
  apply LinearMap.ext
  intro x
  change ((diagonal (clip k g q)).comp (diagonal (raw k g q))) x = x
  rw [diagonal_comp,clip_raw,diagonal_id,AlgHom.id_apply]

theorem up_down : (expand (up k g q)).comp (expand (down k g q)) = stage g q := by
  rw [down,up,straight_expand,straight_expand]
  apply LinearMap.ext
  intro x
  change ((diagonal (raw k g q)).comp (diagonal (clip k g q))) x = diagonal (letterCut g q) x
  rw [diagonal_comp,raw_clip]

theorem up_word (l : List (Index g q)) :
    expand (up k g q) (word l) = word (l.map Subtype.val) := by
  rw [up,straight_expand,AlgHom.toLinearMap_apply,diagonal_word]
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons,raw_single,letter_single,one_smul,ih,← word_append]
    rfl

#print axioms straight_expand
#print axioms down_grade
#print axioms down_up
#print axioms up_down
#print axioms up_word
end Cut
end HigherReconstruction.HHPrimitive

