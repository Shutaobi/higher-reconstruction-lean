import HigherReconstruction.HHBarUnitCut

/-!
# §4: the leftmost-unit filtration and its signed right differential

Fix a marked suspended unit. On the quotient by all its earlier
positions, the left endpoint is absorbed by the adjacent multiplication,
and the remaining terms are exactly b on the left and the one-ended
Hochschild operator on the right.
-/

namespace HigherReconstruction.HHBarMap.Normalization
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open scoped TensorProduct

variable {k A R V : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V] (M : Model k A R) (D : Actions k R V)


abbrev C (k A V : Type*) [Field k] [AddCommGroup V] [Module k V] := Words k A →ₗ[k] V

variable (φ : C k A V)

noncomputable def cut (l : List A) : C k A V := φ.comp (BarMarked.leftMul (word l))

theorem cut_word (l w : List A) : cut φ l (word w) = φ (word (l++w)) := by
  rw [cut,LinearMap.comp_apply,leftMul_apply,word_append]

theorem cut_cut (l w : List A) : cut (cut φ l) w = cut φ (l++w) := by
  apply ext_word
  intro r
  rw [cut_word,cut_word,cut_word,List.append_assoc]

noncomputable def tailOp : C k A V :=
  conv D.right.flip (φ.comp (parity M.g)) M.τ

noncomputable def rightOp : C k A V :=
  φ.comp M.b - tailOp M D φ

theorem rightOp_word (w : List A) :
    rightOp M D φ (word w) = φ (M.b (word w)) - tailOp M D φ (word w) := rfl

theorem rightOp_smul (c : k) : rightOp M D (c • φ) = c • rightOp M D φ := by
  rw [rightOp,rightOp,tailOp,tailOp,LinearMap.smul_comp,LinearMap.smul_comp,
      conv_smul₁,smul_sub]

theorem tailOp_prefix (l r : List A) (a : A) :
    tailOp M D φ (word (l++(r++[a]))) =
    koszulSign k (degree M.g l) • tailOp M D (cut φ l) (word (r++[a])) := by
  rw [tailOp,tailOp,← List.append_assoc,right_term,right_term,cut_word,
    degree_append,koszulSign_add,smul_smul]

theorem tailOp_cut (l w : List A) (ne : w ≠ []) :
    tailOp M D φ (word (l++w)) =
    koszulSign k (degree M.g l) • tailOp M D (cut φ l) (word w) := by
  cases w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton r a => exact tailOp_prefix M D φ l r a

theorem rightOp_unit (r : List A) :
    rightOp M D φ (word (M.u::r)) =
      -φ (word r) - rightOp M D (cut φ [M.u]) (word r) := by
  cases r with
  | nil =>
    have e := right_term M D φ [] M.u
    rw [List.nil_append] at e
    rw [rightOp_word,rightOp_word,b_nil,b_cons,b_nil,front_unit,
       tailOp,tailOp,conv_τ_right_nil,e,
       M.projUnit,D.oneRight]
    simp [degree,sign_zero]
  | cons a r =>
    have t := tailOp_cut M D φ [M.u] (a::r) (by simp)
    rw [List.singleton_append,show degree M.g [M.u] = -1 by simp [degree,M.unitGrade],
      sign_neg_one,neg_smul,one_smul] at t
    rw [rightOp_word,rightOp_word,b_cons,front_unit,t,
      M.unitGrade,sign_neg_one,neg_smul,one_smul,if_neg (by simp),
      map_add,map_neg,map_neg]
    change -φ (word (a::r)) + -(cut φ [M.u]) (M.b (word (a::r))) - _ = _
    abel

def Earlier (i : ℕ) : Prop := ∀ l r : List A, l.length < i → φ (word (l++M.u::r)) = 0

theorem rightOp_mark (l r : List A) :
    rightOp M D φ (word (l++M.u::r)) =
      φ (M.b (word l) * word (M.u::r)) +
      koszulSign k (degree M.g l) • rightOp M D (cut φ l) (word (M.u::r)) +
      (if l.isEmpty then 0 else koszulSign k (degree M.g l) • φ (word (l++r))) := by
  rw [rightOp_word,b_mark,tailOp_cut M D φ l _ (by simp),rightOp_word,
    map_add,map_add,map_smul,apply_ite φ,map_zero,map_smul,smul_sub]
  simp only [cut,LinearMap.comp_apply,leftMul_apply]
  abel

theorem delta_mark (l r : List A) (h : Earlier M φ l.length) :
    delta M D φ (word (l++M.u::r)) =
      φ (M.b (word l) * word (M.u::r)) -
      koszulSign k (degree M.g l) • rightOp M D (cut φ (l++[M.u])) (word r) := by
  have e : delta M D φ = rightOp M D φ + conv D.left M.τ φ := by
    rw [delta_eq,rightOp,tailOp]
    abel
  rw [e,LinearMap.add_apply,rightOp_mark,rightOp_unit,cut_cut,cut_word,smul_sub,smul_neg]
  cases l with
  | nil =>
    simp only [List.nil_append]
    rw [conv_τ_left,M.projUnit,D.oneLeft,
      show degree M.g [] = 0 by rfl,sign_zero,one_smul,one_smul,if_pos (by simp)]
    abel
  | cons a l =>
    simp only [List.cons_append]
    rw [conv_τ_left,h l r (by simp),map_zero,if_neg (by simp)]
    abel

theorem earlier_cut (i : ℕ) (h : Earlier M φ i) (l : List A) (hl : l.length < i) :
    cut φ (l++[M.u]) = 0 := by
  apply ext_word
  intro w
  rw [cut_word,List.append_assoc,List.singleton_append,h l w hl,LinearMap.zero_apply]

theorem earlier_b (i : ℕ) (h : Earlier M φ i) (l r : List A) (hl : l.length < i) :
    φ (M.b (word l) * word (M.u::r)) = 0 := by
  let F := φ.comp (BarMarked.rightMul (word (M.u::r)))
  have hf : Fil i F := by
    intro w hw
    rw [show F (word w) = φ (word w * word (M.u::r)) by rfl,← word_append,h w r hw]
  exact hf.kill (short_mono hl (b_short M l))

theorem earlier_delta (i : ℕ) (h : Earlier M φ i) : Earlier M (delta M D φ) i := by
  intro l r hl
  have h' : Earlier M φ l.length := fun x y hx => h x y (hx.trans hl)
  rw [delta_mark M D φ l r h',earlier_b M φ i h l r hl,earlier_cut M φ i h l hl]
  have e := rightOp_smul M D (0 : C k A V) 0
  rw [zero_smul,zero_smul] at e
  rw [e,LinearMap.zero_apply,smul_zero,sub_zero]

#print axioms delta_mark
#print axioms earlier_delta
end HigherReconstruction.HHBarMap.Normalization

