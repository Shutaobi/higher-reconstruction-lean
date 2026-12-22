import HigherReconstruction.HHBarDifferential

/-!
# §4 (4.2): the two-ended operator squares to zero

The quotient obeys the twisting equation because the projection kills the
unary differential, the product descends, and higher terms have the wrong
weight. Endpoint cancellations use associativity of actual finite cut sums.
-/

namespace HigherReconstruction.HHBarMap

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect
open scoped TensorProduct

variable {k A R V W X Y Z U : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] [AddCommGroup U] [Module k U]

private theorem twice {E : Type*} [AddCommGroup E] (w : List A)
    (F : List A → List A → List A → E) :
    ((splits w).map (fun s =>
      ((splits s.1).map (fun t => F t.1 t.2 s.2)).sum)).sum =
    ((splits w).map (fun s =>
      ((splits s.2).map (fun t => F s.1 t.1 t.2)).sum)).sum := by
  induction w generalizing F with
  | nil => rfl
  | cons a w ih =>
    simp only [splits, List.map_cons, List.map_map, Function.comp_def,
      List.sum_cons, List.map_nil, List.sum_nil, add_zero, List.sum_map_add, add_assoc]
    exact congrArg (_ + ·) (congrArg (_ + ·) (ih (fun l m r => F (a::l) m r)))

theorem conv_assoc (μ : V →ₗ[k] W →ₗ[k] X) (ν : X →ₗ[k] Y →ₗ[k] Z)
    (α : W →ₗ[k] Y →ₗ[k] U) (β : V →ₗ[k] U →ₗ[k] Z)
    (compat : ∀ v w y, ν (μ v w) y = β v (α w y))
    (φ : Words k A →ₗ[k] V) (ψ : Words k A →ₗ[k] W) (χ : Words k A →ₗ[k] Y) :
    conv ν (conv μ φ ψ) χ = conv β φ (conv α ψ χ) := by
  apply ext_word
  intro w
  rw [conv_word, conv_word]
  have h (s : List A × List A) :
      ν (conv μ φ ψ (word s.1)) (χ (word s.2)) =
        ((splits s.1).map (fun t =>
          β (φ (word t.1)) (α (ψ (word t.2)) (χ (word s.2))))).sum := by
    change ν.flip (χ (word s.2)) (conv μ φ ψ (word s.1)) = _
    rw [conv_word, map_list_sum, List.map_map]
    simp only [Function.comp_def, LinearMap.flip_apply, compat]
  simp only [h]
  simp only [conv_word, map_list_sum, List.map_map, Function.comp_def]
  exact twice w (fun l m r => β (φ (word l)) (α (ψ (word m)) (χ (word r))))

theorem conv_neg₁ (μ : V →ₗ[k] W →ₗ[k] X)
    (φ : Words k A →ₗ[k] V) (ψ : Words k A →ₗ[k] W) :
    conv μ (-φ) ψ = -conv μ φ ψ := by simpa using conv_smul₁ μ φ ψ (-1)

theorem conv_neg₂ (μ : V →ₗ[k] W →ₗ[k] X)
    (φ : Words k A →ₗ[k] V) (ψ : Words k A →ₗ[k] W) :
    conv μ φ (-ψ) = -conv μ φ ψ := by simpa using conv_smul₂ μ φ ψ (-1)

theorem conv_sub₁ (μ : V →ₗ[k] W →ₗ[k] X)
    (φ φ' : Words k A →ₗ[k] V) (ψ : Words k A →ₗ[k] W) :
    conv μ (φ - φ') ψ = conv μ φ ψ - conv μ φ' ψ := by
  rw [sub_eq_add_neg, conv_add₁, conv_neg₁, sub_eq_add_neg]

theorem conv_sub₂ (μ : V →ₗ[k] W →ₗ[k] X)
    (φ : Words k A →ₗ[k] V) (ψ ψ' : Words k A →ₗ[k] W) :
    conv μ φ (ψ - ψ') = conv μ φ ψ - conv μ φ ψ' := by
  rw [sub_eq_add_neg, conv_add₂, conv_neg₂, sub_eq_add_neg]

variable (M : Model k A R)

theorem conv_b (μ : V →ₗ[k] W →ₗ[k] X)
    (φ : Words k A →ₗ[k] V) (ψ : Words k A →ₗ[k] W) :
    (conv μ φ ψ).comp M.b = conv μ (φ.comp M.b) ψ +
      conv μ (φ.comp (parity M.g)) (ψ.comp M.b) := by
  have odd : BarCoderivation.Odd M.g M.b := insertion_odd _ _
  unfold BarCoderivation.Odd Relative at odd
  simp only [conv, LinearMap.comp_assoc, odd, LinearMap.add_comp, LinearMap.comp_add]
  simp only [← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.comp_id]

theorem parity_b : (parity M.g).comp M.b = - M.b.comp (parity M.g) := by
  apply ext_word
  intro w
  rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.comp_apply, parity_grade (b_grade M w),
    parity_word, map_smul, koszulSign_add, show koszulSign k 1 = -1 by simp [koszulSign],
    mul_neg_one, neg_smul]

theorem parity_sq (g : A → ℤ) :
    (parity (k:=k) g).comp (parity g) = LinearMap.id := by
  apply ext_word
  intro w
  rw [LinearMap.comp_apply, parity_word, map_smul, parity_word, smul_smul, LinearMap.id_apply]
  unfold koszulSign
  split <;> simp

theorem proj_binary (a b : A) :
    M.proj (M.m [a,b]) = -(M.proj (Finsupp.single a 1) * M.proj (Finsupp.single b 1)) := by
  by_cases h : M.g a = -1 ∧ M.g b = -1
  · exact M.projPair a b h.1 h.2
  have hz : M.proj (M.m [a,b]) = 0 := by
    apply M.proj_kill
    intro i hi
    have ge := M.grade [a,b] (by simp) i hi
    simp [degree] at ge
    have ha := M.nonpos a
    have hb := M.nonpos b
    omega
  rw [hz]
  rcases not_and_or.mp h with ha | hb
  · rw [M.projGrade a ha, zero_mul, neg_zero]
  · rw [M.projGrade b hb, mul_zero, neg_zero]

theorem proj_higher_op (w : List A) (hw : 3 ≤ w.length) : M.proj (M.m w) = 0 := by
  apply M.proj_kill
  intro a ha
  have d := M.grade w (by intro h; simp [h] at hw) a ha
  have bound := degree_le_length M.g M.nonpos w
  omega

theorem twisting : M.τ.comp M.b = -conv (LinearMap.mul k R) M.τ M.τ := by
  have e : M.τ.comp M.b = M.proj.comp (taylor M.m) := by
    rw [Model.τ, Model.b, LinearMap.comp_assoc, corestrict_insertion]
  rw [e]
  apply ext_word
  intro w
  rw [LinearMap.comp_apply, taylor_word, LinearMap.neg_apply]
  match w with
  | [] => simp [conv_τ_left_nil]
  | [a] => simp [conv_τ_left, Model.τ_word, M.projUnary]
  | [a,b] => simp [conv_τ_left, Model.τ_word, proj_binary]
  | a :: b :: c :: w =>
    rw [conv_τ_left, Model.τ_word]
    simp [proj_higher_op M (a::b::c::w) (by simp)]

variable (D : Actions k R V)

theorem delta_sq (φ : Words k A →ₗ[k] V) :
    delta M D (delta M D φ) = 0 := by
  have sq : M.b.comp M.b = 0 := M.square
  have ll := conv_assoc (LinearMap.mul k R) D.left D.left D.left D.mulLeft M.τ M.τ φ
  have rr := conv_assoc D.right.flip D.right.flip (LinearMap.mul k R) D.right.flip
    (fun x a b => (D.mulRight a b x).symm) φ M.τ M.τ
  have lr := conv_assoc D.left D.right.flip D.right.flip D.left
    (fun a x b => (D.commute a b x).symm) M.τ (φ.comp (parity M.g)) M.τ
  have pc : Coal (parity (k:=k) M.g) := parity_coal _
  rw [delta_eq, delta_eq]
  simp only [LinearMap.sub_comp, LinearMap.add_comp, conv_sub₁, conv_sub₂, conv_add₁, conv_add₂]
  rw [conv_b, conv_b, conv_pre _ _ _ pc, conv_pre _ _ _ pc]
  simp only [LinearMap.comp_assoc, sq, LinearMap.comp_zero, parity_b, parity_sq,
    LinearMap.comp_neg, LinearMap.comp_id, twisting, Model.τ_parity,
    conv_neg₁, conv_neg₂, ll, ← rr, lr]
  abel

theorem d_sq (p : ℤ) (φ : cochains k V M.g M.u p) :
    d M D (p+1) (d M D p φ) = 0 :=
  Subtype.ext (delta_sq M D φ.val)

end HigherReconstruction.HHBarMap

#print axioms HigherReconstruction.HHBarMap.d_pull
#print axioms HigherReconstruction.HHBarMap.delta_sq
#print axioms HigherReconstruction.HHBarMap.d_sq

