import HigherReconstruction.HHWordArity
import HigherReconstruction.HHBarDifferential
import HigherReconstruction.BarDesuspension

/-!
# The differential on each arity layer

The leading differential is exactly precomposition by the signed sum of unary
insertions. This is a calculation on the original bar and its two endpoint
actions, not a proposed formula imposed as an additional hypothesis.
-/

namespace HigherReconstruction.HHArityCone.Word
open BarTriangular BarCoderivation BarMarked BarVariation BarDesuspension HHBarMap
noncomputable section
variable {k A B R V : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V] {p : ℤ} {n : ℕ}

def unaryOnly (t : Letters k A →ₗ[k] Letters k A) : List A → Letters k A
  | [a] => t (Finsupp.single a 1)
  | _ => 0

def unaryD (g : A → ℤ) (t : Letters k A →ₗ[k] Letters k A) :
    Words k A →ₗ[k] Words k A := insertionBar g (unaryOnly t)

theorem unaryD_nil (g : A → ℤ) (t : Letters k A →ₗ[k] Letters k A) :
    unaryD g t (word []) = 0 := by
  rw [unaryD, insertionBar_word]
  simp [insertionSites, splits]

theorem sites_cons (a : A) (w : List A) :
    insertionSites (a::w) =
      ((splits w).map fun z => ([], a :: z.1, z.2)) ++
      ((insertionSites w).map fun z => (a :: z.1, z.2.1, z.2.2)) := by
  simp only [insertionSites, splits, List.flatMap_cons, List.filter_cons,
    List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.flatMap_map,
    List.map_flatMap, List.map_map, Function.comp_def]
  have e : (((splits w).map fun z => (a :: z.1, z.2)).filter
      (fun z => !z.1.isEmpty)) = ((splits w).map fun z => (a :: z.1, z.2)) := by
    apply List.filter_eq_self.mpr
    intro t ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    rfl
  rw [e, List.map_map]
  rfl

private theorem leading_site (g : A → ℤ) (t : Letters k A →ₗ[k] Letters k A)
    (a : A) (w : List A) :
    ((splits w).map (fun z => insertAt g (unaryOnly t) ([], a::z.1, z.2))).sum =
      letter (t (Finsupp.single a 1)) * word w := by
  cases w with
  | nil => simp [splits, insertAt, unaryOnly, degree, koszulSign, word_nil]
  | cons b w =>
    simp only [splits, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    have e : ((splits w).map (fun z => insertAt g (unaryOnly t) ([], a::b::z.1, z.2))).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      simp [insertAt, unaryOnly]
    rw [e, add_zero]
    simp [insertAt, unaryOnly, degree, koszulSign, word_nil]

private theorem trailing_site (g : A → ℤ) (t : Letters k A →ₗ[k] Letters k A)
    (a : A) (l : List (ThreePieces A)) :
    (l.map (fun z => insertAt g (unaryOnly t) (a::z.1,z.2.1,z.2.2))).sum =
      koszulSign k (g a) • (word [a] * (l.map (insertAt g (unaryOnly t))).sum) := by
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, mul_add, smul_add]
    congr 1
    simp only [insertAt]
    have e : word (k:=k) (a::z.1) = word [a] * word z.1 := word_append [a] _
    rw [e, show degree g (a::z.1) = g a + degree g z.1 from rfl,
      koszulSign_add, mul_smul, mul_smul_comm, mul_assoc, mul_assoc, mul_assoc]

/-- Signed Leibniz formula on pure tensor words, derived from all insertion sites. -/
theorem unaryD_cons (g : A → ℤ) (t : Letters k A →ₗ[k] Letters k A)
    (a : A) (w : List A) :
    unaryD g t (word (a::w)) = letter (t (Finsupp.single a 1)) * word w +
      koszulSign k (g a) • (word [a] * unaryD g t (word w)) := by
  unfold unaryD
  rw [insertionBar_word, sites_cons, List.map_append, List.sum_append, List.map_map,
      List.map_map, insertionBar_word]
  exact congrArg₂ (· + ·) (leading_site g t a w) (trailing_site g t a _)

private theorem same_length (x : Letters k A) (l r : List A) :
    word l * letter x * word r ∈
      Supported k (fun z => z.length = l.length + 1 + r.length) := by
  have e : letter x ∈ Supported k (fun z => z.length = 1) := by
    apply combination_mem
    intro a _
    exact supported_word rfl
  apply supported_mul (supported_mul
    (supported_word (k:=k) (P:=fun z => z.length = l.length) (w:=l) rfl)
    e (R:=fun z => z.length = l.length + 1) (fun _ _ u v => by simp [u,v]))
    (supported_word (k:=k) (P:=fun z => z.length = r.length) (w:=r) rfl)
  intro a b ha hb
  simp [ha,hb]

private theorem sum_in {W : Type*} [AddCommGroup W] [Module k W] {U : Submodule k W}
    {l : List W} (h : ∀ x ∈ l, x ∈ U) : l.sum ∈ U := by
  induction l with
  | nil => exact U.zero_mem
  | cons x l ih =>
    exact U.add_mem (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem unaryD_length (g : A → ℤ) (t : Letters k A →ₗ[k] Letters k A) (w : List A) :
    unaryD g t (word w) ∈ Supported k (fun z => z.length = w.length) := by
  rw [unaryD, insertionBar_word]
  apply sum_in
  intro x hx
  obtain ⟨⟨l,U,r⟩,mem,rfl⟩ := List.mem_map.mp hx
  obtain ⟨e,ne⟩ := mem_insertionSites.mp mem
  subst w
  apply Submodule.smul_mem
  match U with
  | [] => exact (ne rfl).elim
  | [a] =>
    simp only [List.length_append, List.length_singleton]
    exact same_length _ l r
  | _::_::_ => simp [unaryOnly]

theorem top_insertion (M : Model k A R) (φ : layer k V M.g M.u p n) (w : List A)
    (hw : w.length = n) :
    φ.val.val (M.b (word w)) = φ.val.val (unaryD M.g (unary M.m) (word w)) := by
  rw [Model.b, unaryD, insertionBar_word, insertionBar_word, map_list_sum, map_list_sum,
      List.map_map, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,U,r⟩ mem
  obtain ⟨e,ne⟩ := mem_insertionSites.mp mem
  subst w
  simp only [List.length_append] at hw
  simp only [Function.comp_apply, insertAt, map_smul]
  match U with
  | [] => exact (ne rfl).elim
  | [a] => rw [unaryOnly, unary_single]
  | a::b::s =>
    simp only [unaryOnly, map_zero, mul_zero, zero_mul, smul_zero]
    apply smul_eq_zero_of_right
    apply linear_kill φ.val.val (P:=fun z => z.length = l.length + 1 + r.length)
      _ (same_length _ _ _)
    intro z hz
    apply layer_zero
    simp only [List.length_cons] at hw
    omega

theorem project_d (M : Model k A R) (D : Actions k R V)
    (φ : layer k V M.g M.u p n) :
    (project n (d M D p φ.val)).val.val =
      φ.val.val.comp (unaryD M.g (unary M.m)) := by
  apply ext_word
  intro w
  rw [project_word, LinearMap.comp_apply]
  by_cases hw : w.length = n
  · rw [if_pos hw, d_apply, delta_eq, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.comp_apply, top_insertion M φ w hw]
    have l : conv D.left M.τ φ.val.val (word w) = 0 := by
      cases w with
      | nil => exact conv_τ_left_nil M _ _
      | cons a w =>
        rw [conv_τ_left, layer_zero φ w (by simp only [List.length_cons] at hw; omega), map_zero]
    have r : conv D.right.flip (φ.val.val.comp (parity M.g)) M.τ (word w) = 0 := by
      cases w using List.reverseRecOn with
      | nil => exact conv_τ_right_nil M _ _
      | append_singleton w a =>
        rw [right_term, layer_zero φ w (by
          simp only [List.length_append, List.length_singleton] at hw; omega), map_zero, smul_zero]
    rw [l, r, add_zero, sub_zero]
  · rw [if_neg hw]
    exact (linear_kill φ.val.val (P:=fun z => z.length = w.length)
      (fun z hz => layer_zero φ z (by omega)) (unaryD_length _ _ _)).symm

end
end HigherReconstruction.HHArityCone.Word
