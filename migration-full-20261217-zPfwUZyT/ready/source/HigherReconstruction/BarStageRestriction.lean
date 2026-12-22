import HigherReconstruction.BarBianchi

/-!
# Literal weight-cut stages and their bar diagrams in §4.5

All projections operate on the actual letters and finite tensor
words. A stage can be realized as the image of its idempotent word
projection. The diagram for the zero-on-new-layer lift follows
from the degree bounds and the two existing lower-stage maps,
rather than taking preservation of the defect as an input.
-/

namespace HigherReconstruction.BarStageRestriction

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi

variable {k A B : Type*} [Field k]

def retain (g : A → ℤ) (q : ℤ) (a : A) : Bool := decide (q ≤ g a)

def Retained (g : A → ℤ) (q : ℤ) (w : List A) : Prop :=
  ∀ a ∈ w, q ≤ g a

noncomputable def letterCut (g : A → ℤ) (q : ℤ) : Letters k A →ₗ[k] Letters k A :=
  select (retain g q)

noncomputable def stage (g : A → ℤ) (q : ℤ) : Words k A →ₗ[k] Words k A :=
  (diagonal (letterCut g q)).toLinearMap

noncomputable def truncateTaylor (h : B → ℤ) (q : ℤ) (f : List A → Letters k B)
    (w : List A) : Letters k B := letterCut h q (f w)

private theorem word_ext {M : Type*} [AddCommGroup M] [Module k M]
    {f g : Words k A →ₗ[k] M} (basis : ∀ w, f (word w) = g (word w)) : f = g := by
  apply Finsupp.lhom_ext
  intro i r
  have h : (MonoidAlgebra.single i r : Words k A) = r • word (FreeMonoid.toList i) := by
    unfold word
    have he : FreeMonoid.ofList (FreeMonoid.toList i) = i := rfl
    rw [he,MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
  change f (MonoidAlgebra.single i r) = g (MonoidAlgebra.single i r)
  rw [h,map_smul,map_smul,basis]

theorem letterCut_apply (g : A → ℤ) (q : ℤ) (v : Letters k A) (a : A) :
    letterCut g q v a = if q ≤ g a then v a else 0 := by
  classical
  change (v.filter (fun b => retain g q b = true)) a = _
  rw [Finsupp.filter_apply]
  simp [retain]

theorem letterCut_fixed (g : A → ℤ) (q : ℤ) (v : Letters k A)
    (all : ∀ a ∈ v.support, q ≤ g a) : letterCut g q v = v := by
  ext a
  rw [letterCut_apply]
  by_cases m : a ∈ v.support
  · rw [if_pos (all a m)]
  · rw [Finsupp.notMem_support_iff.mp m]
    split <;> rfl

theorem letterCut_killed (g : A → ℤ) (q : ℤ) (v : Letters k A)
    (all : ∀ a ∈ v.support, g a < q) : letterCut g q v = 0 := by
  ext a
  rw [letterCut_apply,Finsupp.zero_apply]
  by_cases m : a ∈ v.support
  · rw [if_neg (not_le.mpr (all a m))]
  · rw [Finsupp.notMem_support_iff.mp m]
    split <;> rfl

theorem letterCut_support (g : A → ℤ) (q : ℤ) (v : Letters k A)
    {a : A} (ha : a ∈ (letterCut g q v).support) : a ∈ v.support ∧ q ≤ g a := by
  have nz := Finsupp.mem_support_iff.mp ha
  rw [letterCut_apply] at nz
  by_cases keep : q ≤ g a
  · rw [if_pos keep] at nz
    exact ⟨Finsupp.mem_support_iff.mpr nz,keep⟩
  · rw [if_neg keep] at nz
    exact (nz rfl).elim

theorem stage_word_keep (g : A → ℤ) (q : ℤ) (w : List A) (hw : Retained g q w) :
    stage g q (word (k:=k) w) = word w := by
  change diagonal (letterCut g q) (word w) = word w
  rw [diagonal_word]
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,
      letterCut_fixed g q _ (fun b hb => by
        have eq := ((Finsupp.mem_support_single b a (1:k)).mp hb).1
        rw [eq]
        exact hw a List.mem_cons_self),letter_single,one_smul,
      ih (fun b hb => hw b (List.mem_cons_of_mem _ hb)),← word_append]
    rfl

theorem stage_word_drop (g : A → ℤ) (q : ℤ) (w : List A) (hw : ¬ Retained g q w) :
    stage g q (word (k:=k) w) = 0 := by
  classical
  have hx : ∃ a ∈ w, g a < q := by
    by_contra e
    exact hw fun a ha => le_of_not_gt fun lt => e ⟨a,ha,lt⟩
  obtain ⟨a,ha,lt⟩ := hx
  change diagonal (letterCut g q) (word w) = 0
  rw [diagonal_word]
  apply List.prod_eq_zero
  apply List.mem_map.mpr
  refine ⟨a,ha,?_⟩
  rw [letterCut_killed g q _ (fun b hb => by
    obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single b a (1:k)).mp hb
    exact lt),map_zero]

theorem stage_idempotent (g : A → ℤ) (q : ℤ) :
    (stage (k:=k) g q).comp (stage g q) = stage g q := by
  apply word_ext
  intro w
  simp only [LinearMap.comp_apply]
  by_cases h : Retained g q w
  · simp only [stage_word_keep g q w h]
  · simp only [stage_word_drop g q w h,map_zero]

/-- The image of the concrete projection is exactly the span of
words all of whose letters are retained, not just a subset of it. -/
theorem stage_image (g : A → ℤ) (q : ℤ) :
    LinearMap.range (stage (k:=k) g q) = Supported k (Retained g q) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    apply map_mem_of_single (stage g q) x
    intro i _
    change stage g q (word (FreeMonoid.toList i)) ∈ _
    by_cases h : Retained g q (FreeMonoid.toList i)
    · rw [stage_word_keep g q _ h]
      exact supported_word h
    · simp [stage_word_drop g q _ h]
  · intro x hx
    apply map_mem_of_single LinearMap.id x
    intro i hi
    have h := (Finsupp.mem_supported k x).mp hx hi
    change word (k:=k) (FreeMonoid.toList i) ∈ _
    exact ⟨_,stage_word_keep g q _ h⟩

theorem stage_coal (g : A → ℤ) (q : ℤ) : Coal (stage (k:=k) g q) := by
  unfold Coal
  apply word_ext
  intro w
  simp only [LinearMap.comp_apply]
  rw [deconcat_word,map_list_sum,List.map_map]
  by_cases h : Retained g q w
  · rw [stage_word_keep g q _ h,deconcat_word]
    apply congrArg List.sum
    apply List.map_congr_left
    intro ⟨l,r⟩ hp
    have flat := mem_splits.mp hp
    have hl : Retained g q l := fun a ha => h a (flat ▸ List.mem_append_left _ ha)
    have hr : Retained g q r := fun a ha => h a (flat ▸ List.mem_append_right _ ha)
    simp [TensorProduct.map_tmul,stage_word_keep g q l hl,stage_word_keep g q r hr]
  · rw [stage_word_drop g q _ h,map_zero]
    symm
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨⟨l,r⟩,hp,rfl⟩ := List.mem_map.mp hv
    have flat := mem_splits.mp hp
    simp only [Function.comp_apply,TensorProduct.map_tmul]
    by_cases hl : Retained g q l
    · have hr : ¬ Retained g q r := fun hh => h (fun a ha => by
        rcases List.mem_append.mp (flat.symm ▸ ha) with la | ra
        · exact hl a la
        · exact hh a ra)
      simp [stage_word_drop g q r hr]
    · simp [stage_word_drop g q l hl]

/-- Every block that includes a deleted input has a zero projected
coefficient under the given hypothesis. Exhaustiveness of cuts
therefore makes the whole Taylor map factor. -/
theorem expand_stage_factor (g : A → ℤ) (q : ℤ) (f : List A → Letters k B)
    (vanishes : ∀ w, ¬ Retained g q w → f w = 0) :
    (expand f).comp (stage g q) = expand f := by
  apply word_ext
  intro w
  simp only [LinearMap.comp_apply]
  by_cases h : Retained g q w
  · rw [stage_word_keep g q w h]
  · rw [stage_word_drop g q w h,map_zero,expand_word]
    classical
    have hx : ∃ a ∈ w, g a < q := by
      by_contra e
      exact h (fun a ha => le_of_not_gt fun lt => e ⟨a,ha,lt⟩)
    obtain ⟨a,ha,lt⟩ := hx
    symm
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨flat,_⟩ := cut_blocks hp
    obtain ⟨s,hs,as⟩ := List.mem_flatten.mp (flat.symm ▸ ha)
    have nz : ¬ Retained g q s := fun hg => (not_le.mpr lt) (hg a as)
    exact List.prod_eq_zero (List.mem_map.mpr ⟨s,hs,by simp [vanishes s nz]⟩)

/-- Projection of the expanded map is expansion of the projected
coefficients, on actual multiplication of the blocks. -/
theorem stage_expand (h : B → ℤ) (q : ℤ) (f : List A → Letters k B) :
    (stage h q).comp (expand f) = expand (truncateTaylor h q f) := by
  apply word_ext
  intro w
  simp only [LinearMap.comp_apply,expand_word,map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  change diagonal (letterCut h q) ((p.map (letter ∘ f)).prod) =
    (p.map (letter ∘ truncateTaylor h q f)).prod
  rw [map_list_prod,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro s _
  exact diagonal_letter _ _

/-- If one input is omitted, a homogeneous nonpositive Taylor
coefficient cannot survive in a target whose bottom is this stage. -/
theorem taylor_weight_drop (g : A → ℤ) (h : B → ℤ) (q : ℤ) (f : List A → Letters k B)
    (all : ∀ a, g a ≤ -1)
    (grade : ∀ w, w ≠ [] → ∀ b ∈ (f w).support, h b = degree g w)
    (w : List A) (hw : ¬ Retained g q w) :
    letterCut h q (f w) = 0 := by
  classical
  have hx : ∃ a ∈ w, g a < q := by
    by_contra e
    exact hw (fun a ha => le_of_not_gt fun lt => e ⟨a,ha,lt⟩)
  obtain ⟨a,ha,lt⟩ := hx
  have nw : w ≠ [] := List.ne_nil_of_mem ha
  have wg : degree g w < q := by
    obtain ⟨l,r,fac⟩ := List.mem_iff_append.mp ha
    rw [fac,degree_append]
    have l₀ := degree_le_length g all l
    have r₀ := degree_le_length g all r
    change degree g l+(g a+degree g r) < q
    omega
  apply letterCut_killed
  intro b hb
  rw [grade w nw b hb]
  exact wg

theorem taylor_factors (g : A → ℤ) (h : B → ℤ) (q : ℤ) (f : List A → Letters k B)
    (all : ∀ a, g a ≤ -1) (bottom : ∀ b, q ≤ h b)
    (grade : ∀ w, w ≠ [] → ∀ b ∈ (f w).support, h b = degree g w) :
    (expand f).comp (stage g q) = expand f := by
  apply expand_stage_factor
  intro w hw
  have e := taylor_weight_drop g h q f all grade w hw
  rwa [letterCut_fixed h q (f w) (fun a _ => bottom a)] at e


/-- A specified letter contributes its weight and each other input
contributes at most −1. -/
theorem degree_mem_bound (g : A → ℤ) (all : ∀ a, g a ≤ -1) {w : List A} {a : A}
    (mem : a ∈ w) : degree g w ≤ g a - ((w.length:ℤ)-1) := by
  obtain ⟨l,r,fac⟩ := List.mem_iff_append.mp mem
  rw [fac,degree_append,List.length_append,List.length_cons,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  have l₀ := degree_le_length g all l
  have r₀ := degree_le_length g all r
  change degree g l + (g a + degree g r) ≤ g a - ((l.length:ℤ)+(r.length:ℤ)+1-1)
  omega

/-- A minimal operation touching a deleted source letter projects
to zero. The arity-one case uses minimality, not a false degree
claim about arbitrary unary differentials. -/
theorem operation_weight_drop (g : A → ℤ) (q : ℤ) (ops : List A → Letters k A)
    (all : ∀ a, g a ≤ -1) (minimal : ∀ a, ops [a] = 0)
    (one : ∀ w, w ≠ [] → ∀ b ∈ (ops w).support, g b = degree g w + 1)
    (w : List A) (hw : ¬ Retained g q w) : letterCut g q (ops w) = 0 := by
  classical
  have hx : ∃ a ∈ w, g a < q := by
    by_contra e
    exact hw (fun a ha => le_of_not_gt fun lt => e ⟨a,ha,lt⟩)
  obtain ⟨a,ha,lt⟩ := hx
  have nw : w ≠ [] := List.ne_nil_of_mem ha
  have pos : 0 < w.length := List.length_pos_iff.mpr nw
  by_cases arity : w.length = 1
  · obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp arity
    rw [minimal,map_zero]
  · apply letterCut_killed
    intro b hb
    rw [one w nw b hb]
    have bound := degree_mem_bound g all ha
    omega

/-- On P_n the only surviving operations meeting the first omitted
weight q are the two true binary actions, and they land in weight q.
The other argument has original degree zero (suspended weight −1). -/
theorem layer_binary_only
    (g : A → ℤ) (q : ℤ) (deep : q ≤ -2) (ops : List A → Letters k A)
    (all : ∀ a, g a ≤ -1) (bottom : ∀ a, q ≤ g a) (minimal : ∀ a, ops [a] = 0)
    (one : ∀ w, w ≠ [] → ∀ b ∈ (ops w).support, g b = degree g w + 1)
    (w : List A) (a b : A) (wa : a ∈ w) (qa : g a = q) (hb : b ∈ (ops w).support) :
    g b = q ∧ ∃ c, g c = -1 ∧ c ≠ a ∧ (w = [a,c] ∨ w = [c,a]) := by
  have inc := degree_mem_bound g all wa
  have nempty := List.ne_nil_of_mem wa
  have p := List.length_pos_iff.mpr nempty
  have h := one w nempty b hb
  have bn := bottom b
  have noOne : w.length ≠ 1 := fun e => by
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp e
    simp [minimal] at hb
  have len : w.length = 2 := by omega
  obtain ⟨l,r,flat⟩ := List.mem_iff_append.mp wa
  have lsum : l.length + r.length = 1 := by
    rw [flat,List.length_append,List.length_cons] at len
    omega
  cases l with
  | nil =>
    have rl : r.length = 1 := by simpa using lsum
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp rl
    simp only [List.nil_append] at flat
    have eq : degree g w = q + g c := by
      rw [flat]; simp [degree,qa]
    have nc := all c
    have cc : g c = -1 := by omega
    exact ⟨by omega,c,cc,fun eq => by rw [eq,qa] at cc; omega,.inl flat⟩
  | cons c l =>
    have el : l = [] ∧ r = [] := by
      have e : l.length = 0 ∧ r.length = 0 := by
        simp only [List.length_cons] at lsum
        omega
      exact ⟨List.eq_nil_of_length_eq_zero e.1,List.eq_nil_of_length_eq_zero e.2⟩
    obtain ⟨rfl,rfl⟩ := el
    have w' : w = [c,a] := flat
    have eq : degree g w = g c + q := by
      rw [w']; simp [degree,qa]
    have nc := all c
    have cc : g c = -1 := by omega
    exact ⟨by omega,c,cc,fun eq => by rw [eq,qa] at cc; omega,.inr w'⟩

private theorem stage_insert_site (g : A → ℤ) (q : ℤ) (ops : List A → Letters k A)
    (l U r : List A) :
    stage g q (insertAt g ops (l,U,r)) =
      koszulSign k (degree g l) •
        (stage g q (word l) * letter (letterCut g q (ops U)) * stage g q (word r)) := by
  change diagonal (letterCut g q)
    (koszulSign k (degree g l) • (word l * letter (ops U) * word r)) = _
  rw [map_smul,map_mul,map_mul,diagonal_letter]
  rfl

/-- Naturality of the actual insertion differential under the
stage projection. Deleted letters kill either a flank or the
projected middle operation. -/
theorem stage_insertion (g : A → ℤ) (q : ℤ) (ops : List A → Letters k A)
    (all : ∀ a, g a ≤ -1) (minimal : ∀ a, ops [a] = 0)
    (one : ∀ w, w ≠ [] → ∀ b ∈ (ops w).support, g b = degree g w + 1) :
    (stage g q).comp (insertionBar g ops) =
      (insertionBar g (truncateTaylor g q ops)).comp (stage g q) := by
  apply word_ext
  intro w
  simp only [LinearMap.comp_apply]
  rw [insertionBar_word,map_list_sum,List.map_map]
  by_cases h : Retained g q w
  · rw [stage_word_keep g q w h,insertionBar_word]
    apply congrArg List.sum
    apply List.map_congr_left
    intro ⟨l,U,r⟩ hp
    obtain ⟨flat,_⟩ := mem_insertionSites.mp hp
    have hl : Retained g q l := fun a ha => h a (flat ▸ List.mem_append_left _ (List.mem_append_left _ ha))
    have hr : Retained g q r := fun a ha => h a (flat ▸ List.mem_append_right _ ha)
    rw [Function.comp_apply,stage_insert_site,stage_word_keep g q l hl,stage_word_keep g q r hr]
    rfl
  · rw [stage_word_drop g q w h,map_zero]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨⟨l,U,r⟩,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨flat,_⟩ := mem_insertionSites.mp hp
    rw [Function.comp_apply,stage_insert_site]
    by_cases hl : Retained g q l
    · by_cases hr : Retained g q r
      · have hm : ¬ Retained g q U := fun hm => h (fun a ha => by
          rw [← flat,List.mem_append,List.mem_append] at ha
          rcases ha with (ha|ha)|ha
          · exact hl a ha
          · exact hm a ha
          · exact hr a ha)
        rw [operation_weight_drop g q ops all minimal one U hm,map_zero,mul_zero,zero_mul,smul_zero]
      · rw [stage_word_drop g q r hr,mul_zero,smul_zero]
    · rw [stage_word_drop g q l hl,zero_mul,zero_mul,smul_zero]

/-- A padded endomorphism representing the actual stage differential:
on the image of stage it is the ordinary bar expansion of the
truncated operations, and it kills all deleted input tensors. -/
noncomputable def barOnStage (g : A → ℤ) (q : ℤ) (ops : List A → Letters k A) :
    Words k A →ₗ[k] Words k A :=
  (insertionBar g (truncateTaylor g q ops)).comp (stage g q)

theorem barOnStage_restricts (g : A → ℤ) (q : ℤ) (ops : List A → Letters k A) :
    (barOnStage g q ops).comp (stage g q) = barOnStage g q ops := by
  unfold barOnStage
  rw [LinearMap.comp_assoc,stage_idempotent]

theorem stage_bar (g : A → ℤ) (q : ℤ) (ops : List A → Letters k A)
    (all : ∀ a, g a ≤ -1) (minimal : ∀ a, ops [a] = 0)
    (one : ∀ w, w ≠ [] → ∀ b ∈ (ops w).support, g b = degree g w + 1) :
    (stage g q).comp (insertionBar g ops) = (barOnStage g q ops).comp (stage g q) := by
  rw [barOnStage_restricts]
  exact stage_insertion g q ops all minimal one

theorem barOnStage_hits_stage (g : A → ℤ) (q : ℤ) (ops : List A → Letters k A)
    (all : ∀ a, g a ≤ -1) (minimal : ∀ a, ops [a] = 0)
    (one : ∀ w, w ≠ [] → ∀ b ∈ (ops w).support, g b = degree g w + 1) :
    (stage g q).comp (barOnStage g q ops) = barOnStage g q ops := by
  rw [← barOnStage_restricts g q ops,← stage_bar g q ops all minimal one,
    ← LinearMap.comp_assoc,stage_idempotent]

/-- In particular the result actually carries a square-zero
differential, not merely a projected family of operations. -/
theorem barOnStage_square_zero (g : A → ℤ) (q : ℤ) (ops : List A → Letters k A)
    (all : ∀ a, g a ≤ -1) (minimal : ∀ a, ops [a] = 0)
    (one : ∀ w, w ≠ [] → ∀ b ∈ (ops w).support, g b = degree g w + 1)
    (sq : (insertionBar g ops).comp (insertionBar g ops) = 0) :
    (barOnStage g q ops).comp (barOnStage g q ops) = 0 := by
  have eq : (stage g q).comp (insertionBar g ops) = barOnStage g q ops := by
    rw [stage_bar g q ops all minimal one,barOnStage_restricts]
  calc
    (barOnStage g q ops).comp (barOnStage g q ops) =
      ((barOnStage g q ops).comp (stage g q)).comp (insertionBar g ops) := by
        rw [LinearMap.comp_assoc,eq]
    _ = ((stage g q).comp (insertionBar g ops)).comp (insertionBar g ops) := by
        rw [barOnStage_restricts,eq]
    _ = 0 := by rw [LinearMap.comp_assoc,sq,LinearMap.comp_zero]

/-- Both projections in the lower Taylor square are literal:
projection of the target expansion equals expansion of the
retained coefficients applied to the projected source word. -/
theorem lower_taylor_diagram (g : A → ℤ) (h : B → ℤ) (q : ℤ) (f : List A → Letters k B)
    (all : ∀ a, g a ≤ -1)
    (grade : ∀ w, w ≠ [] → ∀ b ∈ (f w).support, h b = degree g w) :
    (stage h q).comp (expand f) = (expand (truncateTaylor h q f)).comp (stage g q) := by
  rw [stage_expand]
  exact (expand_stage_factor g q _ (taylor_weight_drop g h q f all grade)).symm

/-- Identifies the actual weight projection with the projection
deleting exactly the original first omitted layer. -/
theorem first_layer_projection (h : B → ℤ) (q : ℤ) (bottom : ∀ b, q ≤ h b) :
    stage (k:=k) h (q+1) = (diagonal (select (keepLayer h q))).toLinearMap := by
  have eq : retain h (q+1) = keepLayer h q := by
    funext a
    by_cases same : h a = q
    · simp [retain,keepLayer,same]
    · have e : q+1 ≤ h a := by have hb := bottom a; omega
      simp [retain,keepLayer,same,e]
  simp only [stage,letterCut,eq]

private theorem truncateTaylor_idem (h : B → ℤ) (q : ℤ) (f : List A → Letters k B) :
    truncateTaylor h q (truncateTaylor h q f) = truncateTaylor h q f := by
  funext w
  exact letterCut_fixed h q _ (fun _ hb => (letterCut_support h q (f w) hb).2)

theorem truncateTaylor_grade (g : A → ℤ) (h : B → ℤ) (q : ℤ) (f : List A → Letters k B)
    (grade : ∀ w, w ≠ [] → ∀ b ∈ (f w).support, h b = degree g w)
    (w : List A) (hw : w ≠ []) (b : B) (hb : b ∈ (truncateTaylor h q f w).support) :
    h b = degree g w :=
  grade w hw b (letterCut_support h q (f w) hb).1

/-- The first allowed extension is zero on the new cogenerator
layer. We keep the same target basis, so this is the actual
coalgebra map padded by those missing zero coordinates. -/
noncomputable def zeroLift (h : B → ℤ) (q : ℤ) (f : List A → Letters k B) :
    Words k A →ₗ[k] Words k B :=
  expand (truncateTaylor h (q+1) f)

theorem zeroLift_coal (h : B → ℤ) (q : ℤ) (f : List A → Letters k B) :
    Coal (zeroLift h q f) :=
  expand_is_coalgebra _

theorem zeroLift_new_coefficient_zero (h : B → ℤ) (q : ℤ) (f : List A → Letters k B)
    (w : List A) (b : B) (eq : h b = q) :
    corestrict (zeroLift h q f (word w)) b = 0 := by
  have e := LinearMap.congr_fun (corestrict_expand (truncateTaylor h (q+1) f)) (word w)
  change corestrict (zeroLift h q f (word w)) = taylor (truncateTaylor h (q+1) f) (word w) at e
  rw [e,taylor_word]
  cases w with
  | nil => rfl
  | cons a w =>
    change letterCut h (q+1) (f (a::w)) b = 0
    rw [letterCut_apply,eq,if_neg (by omega)]

theorem zeroLift_projects (h : B → ℤ) (q : ℤ) (f : List A → Letters k B) :
    (stage h (q+1)).comp (zeroLift h q f) = zeroLift h q f := by
  unfold zeroLift
  rw [stage_expand,truncateTaylor_idem]

theorem zeroLift_factors (g : A → ℤ) (h : B → ℤ) (q : ℤ) (f : List A → Letters k B)
    (all : ∀ a, g a ≤ -1)
    (grade : ∀ w, w ≠ [] → ∀ b ∈ (f w).support, h b = degree g w) :
    (zeroLift h q f).comp (stage g q) = zeroLift h q f := by
  apply expand_stage_factor
  intro w hw
  have e := taylor_weight_drop g h q (truncateTaylor h (q+1) f) all
    (truncateTaylor_grade g h (q+1) f grade) w hw
  rw [letterCut_fixed h q _ (fun b hb => by
    have eq := (letterCut_support h (q+1) (f w) hb).2
    omega)] at e
  exact e

theorem correction_projects_same (h : B → ℤ) (q : ℤ) (f t : List A → Letters k B)
    (top : ∀ w a, a ∈ (t w).support → h a = q) :
    (stage h (q+1)).comp (expand (f+t)) = (stage h (q+1)).comp (expand f) := by
  rw [stage_expand,stage_expand]
  congr 1
  funext w
  have killed := letterCut_killed h (q+1) (t w) (fun a ha => by have e := top w a ha; omega)
  simp [truncateTaylor,Pi.add_apply,killed]

/-- It is enough to know the supplied lower map commutes with the
lower bar on *retained basis words*. Projection of the original
defect to the lower stage is then proved, not supplied. -/
theorem lower_defect_of_stage_compat
    (g : A → ℤ) (h : B → ℤ) (q : ℤ)
    (ops : List A → Letters k A) (ops' : List B → Letters k B) (f : List A → Letters k B)
    (all : ∀ a, g a ≤ -1) (all' : ∀ a, h a ≤ -1)
    (min : ∀ a, ops [a] = 0) (min' : ∀ a, ops' [a] = 0)
    (one : ∀ w, w ≠ [] → ∀ a ∈ (ops w).support, g a = degree g w + 1)
    (one' : ∀ w, w ≠ [] → ∀ a ∈ (ops' w).support, h a = degree h w + 1)
    (grade : ∀ w, w ≠ [] → ∀ b ∈ (f w).support, h b = degree g w)
    (compat : ∀ w, Retained g q w →
      barOnStage h q ops' (expand (truncateTaylor h q f) (word w)) =
        expand (truncateTaylor h q f) (barOnStage g q ops (word w))) :
    (stage h q).comp (defect (expand f) (insertionBar g ops) (insertionBar h ops')) = 0 := by
  let f₀ := expand (truncateTaylor h q f)
  have fact : f₀.comp (stage g q) = f₀ := expand_stage_factor g q _
    (taylor_weight_drop g h q f all grade)
  have chain : (barOnStage h q ops').comp f₀ = f₀.comp (barOnStage g q ops) := by
    apply word_ext
    intro w
    simp only [LinearMap.comp_apply]
    by_cases hw : Retained g q w
    · exact compat w hw
    · have killed := stage_word_drop (k:=k) g q w hw
      have f₀z := LinearMap.congr_fun fact (word w)
      simp only [LinearMap.comp_apply,killed,map_zero] at f₀z
      have b₀z := LinearMap.congr_fun (barOnStage_restricts g q ops) (word w)
      simp only [LinearMap.comp_apply,killed,map_zero] at b₀z
      simp [← f₀z,← b₀z]
  exact lower_defect_zero (expand f) f₀ (stage g q) (stage h q)
    (insertionBar g ops) (insertionBar h ops') (barOnStage g q ops) (barOnStage h q ops')
    (lower_taylor_diagram g h q f all grade) (stage_bar g q ops all min one)
    (stage_bar h q ops' all' min' one') chain

/-- Explicit input accepted by BarBianchi's omitted-layer
calculation: the zero-on-q Taylor lift and the actual lower
commuting map imply precisely that its lower defect vanishes. -/
theorem zeroLift_lower_defect
    (g : A → ℤ) (h : B → ℤ) (q : ℤ)
    (ops : List A → Letters k A) (ops' : List B → Letters k B) (f : List A → Letters k B)
    (all : ∀ a, g a ≤ -1) (all' : ∀ a, h a ≤ -1) (bottom : ∀ a, q ≤ h a)
    (min : ∀ a, ops [a] = 0) (min' : ∀ a, ops' [a] = 0)
    (one : ∀ w, w ≠ [] → ∀ a ∈ (ops w).support, g a = degree g w + 1)
    (one' : ∀ w, w ≠ [] → ∀ a ∈ (ops' w).support, h a = degree h w + 1)
    (grade : ∀ w, w ≠ [] → ∀ b ∈ (f w).support, h b = degree g w)
    (compat : ∀ w, Retained g (q+1) w →
      barOnStage h (q+1) ops' (zeroLift h q f (word w)) =
        zeroLift h q f (barOnStage g (q+1) ops (word w))) :
    (diagonal (select (keepLayer h q))).toLinearMap.comp
      (defect (zeroLift h q f) (insertionBar g ops) (insertionBar h ops')) = 0 := by
  rw [← first_layer_projection h q bottom]
  apply lower_defect_of_stage_compat g h (q+1) ops ops' (truncateTaylor h (q+1) f)
    all all' min min' one one' (truncateTaylor_grade g h (q+1) f grade)
  intro w hw
  simpa only [truncateTaylor_idem,zeroLift] using compat w hw

/-- Nested word truncations are the stricter weight projection
regardless of the order of composition. -/
theorem stages_comp (g : A → ℤ) (q r : ℤ) (le : q ≤ r) :
    (stage (k:=k) g r).comp (stage g q) = stage g r ∧
    (stage (k:=k) g q).comp (stage g r) = stage g r := by
  have both : ∀ w, (stage (k:=k) g r) (stage g q (word w)) = stage g r (word w) ∧
      (stage (k:=k) g q) (stage g r (word w)) = stage g r (word w) := by
    intro w
    by_cases hr : Retained g r w
    · have hq : Retained g q w := fun a ha => le.trans (hr a ha)
      simp only [stage_word_keep g q w hq,stage_word_keep g r w hr,and_self]
    · by_cases hq : Retained g q w
      · simp only [stage_word_keep g q w hq,stage_word_drop g r w hr,map_zero,and_self]
      · simp only [stage_word_drop g q w hq,stage_word_drop g r w hr,map_zero,and_self]
  exact ⟨word_ext fun w => (both w).1, word_ext fun w => (both w).2⟩

/-- The actual retained submodule. It is exactly the span of
the retained words by stage_image. -/
noncomputable abbrev StageImage (k : Type*) [Field k] (g : A → ℤ) (q : ℤ) :=
  LinearMap.range (stage (k:=k) g q)

/-- The lower truncation on the image of the earlier stage. -/
noncomputable def stageBetween (g : A → ℤ) (q r : ℤ) :
    StageImage k g q →ₗ[k] StageImage k g r :=
  ((stage g r).comp (StageImage k g q).subtype).codRestrict _
    (fun v => ⟨v.1,rfl⟩)

theorem stageBetween_surjective (g : A → ℤ) (q r : ℤ) (le : q ≤ r) :
    Function.Surjective (stageBetween (k:=k) g q r) := by
  intro v
  obtain ⟨x,hx⟩ := v.2
  have h : stage g q v.1 = v.1 := by
    rw [← hx]
    exact LinearMap.congr_fun (stages_comp g q r le).2 x
  refine ⟨⟨v.1,⟨v.1,h⟩⟩,Subtype.ext ?_⟩
  change stage g r v.1 = v.1
  rw [← hx]
  exact LinearMap.congr_fun (stage_idempotent g r) x

/-- Restrict the genuine padded differential to the retained
word submodule. -/
noncomputable def imageBar (g : A → ℤ) (q : ℤ) (ops : List A → Letters k A)
    (all : ∀ a, g a ≤ -1) (minimal : ∀ a, ops [a] = 0)
    (one : ∀ w, w ≠ [] → ∀ b ∈ (ops w).support, g b = degree g w + 1) :
    StageImage k g q →ₗ[k] StageImage k g q :=
  ((barOnStage g q ops).comp (StageImage k g q).subtype).codRestrict _
    (fun v => ⟨barOnStage g q ops v.1,
      LinearMap.congr_fun (barOnStage_hits_stage g q ops all minimal one) v.1⟩)

theorem stageBetween_commutes (g : A → ℤ) (q r : ℤ) (le : q ≤ r)
    (ops : List A → Letters k A)
    (all : ∀ a, g a ≤ -1) (minimal : ∀ a, ops [a] = 0)
    (one : ∀ w, w ≠ [] → ∀ b ∈ (ops w).support, g b = degree g w + 1) :
    (stageBetween (k:=k) g q r).comp (imageBar g q ops all minimal one) =
      (imageBar g r ops all minimal one).comp (stageBetween g q r) := by
  have l : (stage g r).comp (barOnStage g q ops) = barOnStage g r ops := by
    have e_q := stage_bar g q ops all minimal one
    have e_r := stage_bar g r ops all minimal one
    rw [barOnStage_restricts] at e_q e_r
    rw [← e_q,← LinearMap.comp_assoc,(stages_comp g q r le).1,e_r]
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change stage g r (barOnStage g q ops v.1) = barOnStage g r ops (stage g r v.1)
  exact (LinearMap.congr_fun l v.1).trans
    ((LinearMap.congr_fun (barOnStage_restricts g r ops) v.1).symm)

theorem imageBar_square_zero (g : A → ℤ) (q : ℤ)
    (ops : List A → Letters k A)
    (all : ∀ a, g a ≤ -1) (minimal : ∀ a, ops [a] = 0)
    (one : ∀ w, w ≠ [] → ∀ b ∈ (ops w).support, g b = degree g w + 1)
    (sq : (insertionBar g ops).comp (insertionBar g ops) = 0) :
    (imageBar g q ops all minimal one).comp (imageBar g q ops all minimal one) = 0 := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact LinearMap.congr_fun (barOnStage_square_zero g q ops all minimal one sq) v.1

/-- If the corrected Taylor map is already a bar chain map, its
degree-zero factorization is also a chain map between the actual
stage differentials. No further chain compatibility at P_n is
postulated. -/
theorem chain_factors_stage
    (g : A → ℤ) (h : B → ℤ) (q : ℤ)
    (ops : List A → Letters k A) (ops' : List B → Letters k B) (f : List A → Letters k B)
    (all : ∀ a, g a ≤ -1) (all' : ∀ a, h a ≤ -1) (bottom : ∀ a, q ≤ h a)
    (min : ∀ a, ops [a] = 0) (min' : ∀ a, ops' [a] = 0)
    (one : ∀ w, w ≠ [] → ∀ a ∈ (ops w).support, g a = degree g w + 1)
    (one' : ∀ w, w ≠ [] → ∀ a ∈ (ops' w).support, h a = degree h w + 1)
    (grade : ∀ w, w ≠ [] → ∀ b ∈ (f w).support, h b = degree g w)
    (chain : (insertionBar h ops').comp (expand f) = (expand f).comp (insertionBar g ops)) :
    ((barOnStage h q ops').comp (expand f)) = (expand f).comp (barOnStage g q ops) := by
  have hf : (stage h q).comp (expand f) = expand f := by
    rw [stage_expand]
    congr 1
    funext w
    apply letterCut_fixed
    intro a _
    exact bottom a
  have hg := taylor_factors g h q f all bottom grade
  have qb := stage_bar g q ops all min one
  have qb' := stage_bar h q ops' all' min' one'
  rw [barOnStage_restricts] at qb qb'
  rw [← qb,← qb',LinearMap.comp_assoc,chain,← LinearMap.comp_assoc,hf,
    ← LinearMap.comp_assoc,hg]

/-- Apply the projection result to arbitrary actual odd uncurved
bar codifferentials, reconstructed from their own corestrictions.
This is the comparison used when b is not initially written with
insertionBar syntax. -/
theorem actual_bar_projects (g : A → ℤ) (q : ℤ) (b : Words k A →ₗ[k] Words k A)
    (odd : Odd g b) (uncurved : b 1 = 0) (all : ∀ a, g a ≤ -1)
    (minimal : ∀ a, corestrict (b (word [a])) = 0)
    (one : ∀ w, w ≠ [] → ∀ a ∈ (corestrict (b (word w))).support, g a = degree g w + 1) :
    (stage g q).comp b =
      (barOnStage g q (fun w => corestrict (b (word w)))).comp (stage g q) := by
  have h := stage_bar g q (fun w => corestrict (b (word w))) all minimal one
  rwa [source_is_insertion g odd uncurved] at h

/-- Negative control: if a unary operation raises a deleted
weight −2 letter to retained weight −1, degree considerations
alone do not make the ordinary tensor cutoff commute. -/
def nonminimalWeight : Bool → ℤ
  | false => -2
  | true => -1

noncomputable def nonminimalOp (w : List Bool) : Letters k Bool :=
  if w = [false] then Finsupp.single true 1 else 0

theorem nonminimal_counterexample :
    (stage (k:=k) nonminimalWeight (-1)).comp (insertionBar nonminimalWeight nonminimalOp) ≠
      (insertionBar nonminimalWeight (truncateTaylor nonminimalWeight (-1) nonminimalOp)).comp
        (stage nonminimalWeight (-1)) := by
  intro eq
  have e := LinearMap.congr_fun eq (word [false])
  simp only [LinearMap.comp_apply] at e
  have insert : insertionBar nonminimalWeight nonminimalOp (word (k:=k) [false]) = word [true] := by
    simp [insertionBar_word,insertionSites,splits,insertAt,nonminimalOp,degree,koszulSign,word_nil,
      letter_single]
  rw [insert,stage_word_keep _ _ _ (by simp [Retained,nonminimalWeight]),
    stage_word_drop _ _ _ (by simp [Retained,nonminimalWeight]),map_zero] at e
  have h : coeff [true] (word (k:=k) [true]) = 0 := by rw [e,map_zero]
  rw [coeff_word,if_pos rfl] at h
  exact one_ne_zero h
end HigherReconstruction.BarStageRestriction

#print axioms HigherReconstruction.BarStageRestriction.stage_image
#print axioms HigherReconstruction.BarStageRestriction.stage_idempotent
#print axioms HigherReconstruction.BarStageRestriction.stage_coal
#print axioms HigherReconstruction.BarStageRestriction.stage_expand
#print axioms HigherReconstruction.BarStageRestriction.taylor_factors
#print axioms HigherReconstruction.BarStageRestriction.operation_weight_drop
#print axioms HigherReconstruction.BarStageRestriction.layer_binary_only
#print axioms HigherReconstruction.BarStageRestriction.stage_insertion
#print axioms HigherReconstruction.BarStageRestriction.barOnStage_square_zero
#print axioms HigherReconstruction.BarStageRestriction.lower_taylor_diagram
#print axioms HigherReconstruction.BarStageRestriction.first_layer_projection
#print axioms HigherReconstruction.BarStageRestriction.zeroLift_new_coefficient_zero
#print axioms HigherReconstruction.BarStageRestriction.zeroLift_factors
#print axioms HigherReconstruction.BarStageRestriction.correction_projects_same
#print axioms HigherReconstruction.BarStageRestriction.lower_defect_of_stage_compat
#print axioms HigherReconstruction.BarStageRestriction.zeroLift_lower_defect
#print axioms HigherReconstruction.BarStageRestriction.stageBetween_surjective
#print axioms HigherReconstruction.BarStageRestriction.stageBetween_commutes
#print axioms HigherReconstruction.BarStageRestriction.imageBar_square_zero
#print axioms HigherReconstruction.BarStageRestriction.chain_factors_stage
#print axioms HigherReconstruction.BarStageRestriction.actual_bar_projects
#print axioms HigherReconstruction.BarStageRestriction.nonminimal_counterexample
