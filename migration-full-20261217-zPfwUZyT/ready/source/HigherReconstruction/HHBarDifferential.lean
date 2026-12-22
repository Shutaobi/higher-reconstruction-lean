import Mathlib.LinearAlgebra.Basis.VectorSpace
import HigherReconstruction.HHBarConvolution

/-!
# §4 (4.2): the signed operator restricts to normalized homogeneous cochains

We check that the two endpoint terms cancel the adjacent binary unit terms,
even in arity one. The source-unit projection in BarNormalizedDefect is used
only after a proof that the unary contribution vanishes on degenerate inputs.
-/

namespace HigherReconstruction.HHBarMap

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect
open scoped TensorProduct

variable {k A B R V W : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

private theorem sum_once {I : Type*} (F : I → V) {l : List I} (nd : l.Nodup)
    (i : I) (mem : i ∈ l) (zero : ∀ j ∈ l, j ≠ i → F j = 0) :
    (l.map F).sum = F i := by
  induction l with
  | nil => simp at mem
  | cons j l ih =>
    obtain ⟨hj,nd'⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with h|h
    · subst j
      have z : (l.map F).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
        exact zero x (List.mem_cons_of_mem _ hx) (by intro e; exact hj (e ▸ hx))
      rw [z, add_zero]
    · have ne : j ≠ i := by intro e; exact hj (e.symm ▸ h)
      rw [zero j List.mem_cons_self ne, zero_add, ih nd' h]
      exact fun x hx => zero x (List.mem_cons_of_mem _ hx)

variable (M : Model k A R)

theorem conv_τ_left (μ : R →ₗ[k] V →ₗ[k] W) (φ : Words k A →ₗ[k] V)
    (a : A) (w : List A) :
    conv μ M.τ φ (word (a::w)) = μ (M.proj (Finsupp.single a 1)) (φ (word w)) := by
  rw [conv_word, sum_once _ (splits_nodup (a::w)) ([a],w) (mem_splits.mpr rfl)]
  · simp only [Model.τ_word]
  · rintro ⟨l,r⟩ mem ne
    rw [Model.τ_word]
    match l with
    | [] => simp
    | [x] =>
      have he : x = a ∧ r = w := List.cons.inj (mem_splits.mp mem)
      exact (ne (Prod.ext (by simp [he.1]) he.2)).elim
    | _ :: _ :: _ => simp

theorem conv_τ_right (μ : V →ₗ[k] R →ₗ[k] W) (φ : Words k A →ₗ[k] V)
    (w : List A) (a : A) :
    conv μ φ M.τ (word (w++[a])) = μ (φ (word w)) (M.proj (Finsupp.single a 1)) := by
  rw [conv_word, sum_once _ (splits_nodup _) (w,[a]) (mem_splits.mpr rfl)]
  · simp only [Model.τ_word]
  · rintro ⟨l,r⟩ mem ne
    rw [Model.τ_word]
    match r with
    | [] => simp
    | [x] =>
      have he := congrArg List.reverse (mem_splits.mp mem)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.cons.injEq] at he
      exact (ne (Prod.ext (List.reverse_injective he.2) (by simp [he.1]))).elim
    | _ :: _ :: _ => simp

theorem conv_τ_left_nil (μ : R →ₗ[k] V →ₗ[k] W) (φ : Words k A →ₗ[k] V) :
    conv μ M.τ φ (word []) = 0 := by simp [conv_word, splits, Model.τ_word]

theorem conv_τ_right_nil (μ : V →ₗ[k] R →ₗ[k] W) (φ : Words k A →ₗ[k] V) :
    conv μ φ M.τ (word []) = 0 := by simp [conv_word, splits, Model.τ_word]

theorem right_term (D : Actions k R V) (φ : Words k A →ₗ[k] V) (w : List A) (a : A) :
    conv D.right.flip (φ.comp (parity M.g)) M.τ (word (w++[a])) =
      koszulSign k (degree M.g w) • D.right (M.proj (Finsupp.single a 1)) (φ (word w)) := by
  rw [conv_τ_right, LinearMap.flip_apply, LinearMap.comp_apply, parity_word, map_smul, map_smul]

private theorem list_mem {U : Submodule k V} {l : List V} (h : ∀ a ∈ l, a ∈ U) :
    l.sum ∈ U := by
  induction l with
  | nil => exact U.zero_mem
  | cons a l ih => exact U.add_mem (h _ List.mem_cons_self) (ih fun x hx => h _ (List.mem_cons_of_mem _ hx))

theorem b_grade (w : List A) : M.b (word w) ∈ Homogeneous k M.g (degree M.g w + 1) := by
  rw [Model.b, insertionBar_word]
  apply list_mem
  intro p hp
  obtain ⟨⟨l,U,r⟩,mem,rfl⟩ := List.mem_map.mp hp
  obtain ⟨e,ne⟩ := mem_insertionSites.mp mem
  subst w
  rw [degree_append,degree_append,show degree M.g l + degree M.g U + degree M.g r + 1 =
      degree M.g l + (degree M.g U + 1) + degree M.g r by omega]
  exact Submodule.smul_mem _ _
    (grade_mul (grade_mul (word_grade M.g l) (letter_grade (M.grade U ne))) (word_grade M.g r))

theorem b_short (w : List A) : M.b (word w) ∈ Short k A (w.length + 1) := by
  rw [Model.b, insertionBar_word]
  apply list_mem
  intro p hp
  obtain ⟨⟨l,U,r⟩,mem,rfl⟩ := List.mem_map.mp hp
  obtain ⟨e,ne⟩ := mem_insertionSites.mp mem
  subst w
  have pos := List.length_pos_iff.mpr ne
  apply Submodule.smul_mem
  apply short_mono _ (mul_short (l.length + 1) r.length
    (mul_short l.length 1 (word_short l (by omega)) (letter_short (M.m U))) (word_short r (by omega)))
  simp only [List.length_append]
  omega

theorem Fil.delta {n : ℕ} {φ : Words k A →ₗ[k] V} (hφ : Fil n φ)
    (M : Model k A R) (D : Actions k R V) : Fil n (HHBarMap.delta M D φ) := by
  intro w hw
  have ha : φ (M.b (word w)) = 0 := hφ.kill (short_mono hw (b_short M w))
  have hl : conv D.left M.τ φ (word w) = 0 := by
    cases w with
    | nil => exact conv_τ_left_nil M _ _
    | cons a w =>
      rw [conv_τ_left, hφ _ (by simp only [List.length_cons] at hw; omega), map_zero]
  have hr : conv D.right.flip (φ.comp (parity M.g)) M.τ (word w) = 0 := by
    cases w using List.reverseRecOn with
    | nil => exact conv_τ_right_nil M _ _
    | append_singleton w a =>
      rw [right_term, hφ _ (by simp only [List.length_append,List.length_singleton] at hw; omega),
        map_zero, smul_zero]
  rw [delta_eq, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, ha, hl, hr]
  simp

theorem delta_grade (D : Actions k R V) {p : ℤ} {φ : Words k A →ₗ[k] V}
    (hφ : φ ∈ cochains k V M.g M.u p) (w : List A) (off : degree M.g w ≠ -(p+1)) :
    delta M D φ (word w) = 0 := by
  have ha : φ (M.b (word w)) = 0 :=
    linear_kill φ (P := fun z => degree M.g z = degree M.g w + 1)
      (fun z hz => mem_cochains.mp hφ z (.inr (by omega))) (b_grade M w)
  have hl : conv D.left M.τ φ (word w) = 0 := by
    cases w with
    | nil => exact conv_τ_left_nil M _ _
    | cons a w =>
      rw [conv_τ_left]
      by_cases g : M.g a = -1
      · change M.g a + degree M.g w ≠ _ at off
        rw [mem_cochains.mp hφ w (.inr (by omega)), map_zero]
      · rw [M.projGrade a g, map_zero]; rfl
  have hr : conv D.right.flip (φ.comp (parity M.g)) M.τ (word w) = 0 := by
    cases w using List.reverseRecOn with
    | nil => exact conv_τ_right_nil M _ _
    | append_singleton w a =>
      rw [right_term]
      by_cases g : M.g a = -1
      · rw [degree_append, show degree M.g [a] = -1 by simp [degree,g]] at off
        rw [mem_cochains.mp hφ w (.inr (by omega)), map_zero, smul_zero]
      · rw [M.projGrade a g, map_zero, LinearMap.zero_apply, smul_zero]
  rw [delta_eq, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, ha, hl, hr]
  simp

private noncomputable def noUnary (w : List A) : Letters k A :=
  if w.length = 1 then 0 else M.m w

private theorem noUnary_unit : UnitOps M.g M.u (noUnary M) where
  degree_unit := M.unitGrade
  unary_zero := by intro a; simp [noUnary]
  unit_left := by intro a; simp [noUnary, M.unitLeft]
  unit_right := by intro a; simp [noUnary, M.unitRight]
  higher_zero := by intro w hw len; simp [noUnary, M.unitHigher w hw len]

private theorem forget_unary {φ : Words k A →ₗ[k] V}
    (norm : ∀ w, M.u ∈ w → φ (word w) = 0) (w : List A) (hw : M.u ∈ w) :
    φ (M.b (word w)) = φ (insertionBar M.g (noUnary M) (word w)) := by
  rw [Model.b, insertionBar_word, insertionBar_word, map_list_sum, map_list_sum,
    List.map_map, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,U,r⟩ mem
  simp only [Function.comp_apply, insertAt]
  by_cases e : U.length = 1
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp e
    have h := mem_insertionSites.mp mem
    rw [← h.1] at hw
    simp only [List.mem_append, List.mem_singleton] at hw
    rw [show noUnary M [a] = 0 by simp [noUnary], map_zero, mul_zero, zero_mul, smul_zero,
      map_zero, map_smul]
    apply smul_eq_zero_of_right
    rcases hw with (hl|ha)|hr
    · apply linear_kill φ (P := fun z => M.u ∈ z) norm
      exact supported_mul (supported_mul (supported_word hl) (supported_any _) (R:=fun z => M.u ∈ z)
        (fun _ _ h _ => List.mem_append_left _ h)) (supported_any _)
        (fun _ _ h _ => List.mem_append_left _ h)
    · subst a
      rw [M.unitUnary, map_zero, mul_zero, zero_mul, map_zero]
    · apply linear_kill φ (P := fun z => M.u ∈ z) norm
      exact supported_mul (supported_any _) (supported_word hr)
        (fun _ _ _ h => List.mem_append_right _ h)
  · rw [noUnary, if_neg e]

private theorem eval_taylor_nonempty (φ : Words k A →ₗ[k] Letters k B)
    (m : List A → Letters k A) (w : List A) :
    taylor (fun z => φ (word z)) (insertionBar M.g m (word w)) =
      φ (insertionBar M.g m (word w)) := by
  apply sub_eq_zero.mp
  apply linear_kill (taylor (fun z => φ (word z)) - φ) (P := fun z => 1 ≤ z.length)
  · intro z hz
    rw [LinearMap.sub_apply, taylor_word]
    cases z with
    | nil => simp at hz
    | cons a z => exact sub_self _
  · rw [insertionBar_word]
    apply list_mem
    intro p hp
    obtain ⟨⟨l,U,r⟩,_,rfl⟩ := List.mem_map.mp hp
    apply Submodule.smul_mem
    exact atLeast_mul (atLeast_mul (atLeast_zero _) (atLeast_letter _)) (atLeast_zero _)

theorem source_unit {φ : Words k A →ₗ[k] V}
    (norm : ∀ w, M.u ∈ w → φ (word w) = 0) (L P : List A) :
    φ (M.b (word (L++M.u::P))) =
      (if !L.isEmpty then koszulSign k (degree M.g L) • φ (word (L++P)) else 0) +
      (if !P.isEmpty then -(koszulSign k (degree M.g L) • φ (word (L++P))) else 0) := by
  rw [forget_unary M norm _ (by simp)]
  let e := (Module.Free.chooseBasis k V).repr
  let ψ := e.toLinearMap.comp φ
  have ns : Normalized M.u (fun z => ψ (word z)) := by
    intro z hz _
    simp [ψ, norm z hz]
  apply e.injective
  change ψ (insertionBar M.g (noUnary M) (word (L++M.u::P))) = _
  rw [← eval_taylor_nonempty M ψ, source_unit_projection _ _ _ _ ns (noUnary_unit M)]
  simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, map_add, apply_ite e,
    map_smul, map_zero, map_neg]

variable (D : Actions k R V)

theorem left_unit {φ : Words k A →ₗ[k] V}
    (norm : ∀ w, M.u ∈ w → φ (word w) = 0) (L P : List A) :
    conv D.left M.τ φ (word (L++M.u::P)) =
      if L.isEmpty then φ (word (L++P)) else 0 := by
  cases L with
  | nil => simp only [List.nil_append, conv_τ_left, M.projUnit,D.oneLeft,List.isEmpty_nil, if_true]
  | cons a L =>
    rw [List.cons_append, conv_τ_left, norm _ (by simp), map_zero]
    simp

theorem right_unit {φ : Words k A →ₗ[k] V}
    (norm : ∀ w, M.u ∈ w → φ (word w) = 0) (L P : List A) :
    conv D.right.flip (φ.comp (parity M.g)) M.τ (word (L++M.u::P)) =
      if P.isEmpty then koszulSign k (degree M.g L) • φ (word (L++P)) else 0 := by
  cases P using List.reverseRecOn with
  | nil => simp only [right_term, M.projUnit,D.oneRight,List.isEmpty_nil,List.append_nil, if_true]
  | append_singleton P a =>
    rw [← List.cons_append, ← List.append_assoc, right_term, norm _ (by simp), map_zero, smul_zero]
    simp

theorem delta_normalized {φ : Words k A →ₗ[k] V}
    (norm : ∀ w, M.u ∈ w → φ (word w) = 0) (w : List A) (hw : M.u ∈ w) :
    delta M D φ (word w) = 0 := by
  obtain ⟨L,P,rfl⟩ := List.mem_iff_append.mp hw
  rw [delta_eq, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    source_unit M norm, left_unit M D norm, right_unit M D norm]
  cases L <;> cases P <;> simp [degree, koszulSign]

theorem delta_mem {p : ℤ} {φ : Words k A →ₗ[k] V} (hφ : φ ∈ cochains k V M.g M.u p) :
    delta M D φ ∈ cochains k V M.g M.u (p+1) := by
  apply mem_cochains.mpr
  rintro w (hw|hw)
  · exact delta_normalized M D (fun z hz => mem_cochains.mp hφ z (.inl hz)) w hw
  · exact delta_grade M D hφ w hw

noncomputable def d (p : ℤ) :
    cochains k V M.g M.u p →ₗ[k] cochains k V M.g M.u (p+1) :=
  (delta M D).restrict fun _ h => delta_mem M D h

@[simp] theorem d_apply (p : ℤ) (φ : cochains k V M.g M.u p) :
    (d M D p φ).val = delta M D φ.val := rfl

theorem d_pull (N : Model k B R) {f : List A → Letters k B}
    (gr : Graded M.g N.g f) (st : Strict M.u N.u f) (id0 : M.UnaryOnH0 N f)
    (amap : N.b.comp (expand f) = (expand f).comp M.b) (p : ℤ)
    (φ : cochains k V N.g N.u p) :
    d M D p (pull gr st p φ) = pull gr st (p+1) (d N D p φ) :=
  Subtype.ext (delta_pull M N D gr id0 amap _)

end HigherReconstruction.HHBarMap
