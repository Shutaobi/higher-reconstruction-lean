import HigherReconstruction.HHBarCanonicalGrade

/-!
# §4: calculating the first possibly nonzero Taylor coefficient

This is the arity-local version of BarCoderivation.Relative.detect.
At the first open arity a relative coderivation is primitive, so it is
a literal letter. Applied to a difference of two coalgebra maps this
also gives the exact change in the twisting equation, with no hypothesis
on the unprocessed arities.
-/
noncomputable section
namespace HigherReconstruction.HHBarMap.DGSide.Lift
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
  HigherReconstruction.BarBianchi HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.HHPrimitive
open scoped TensorProduct
universe u
variable {k I J R R' A S Q : Type u} [Field k]
  [Ring R] [Algebra k R] [Ring R'] [Algebra k R']
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q]
  {M : Model k A S} {P : DGSide M Q} {c : ℤ}
  {N : Model k I R} {N' : Model k J R'}


private theorem relative_part {F G D : Words k I →ₗ[k] Words k J}
    (rel : Relative F G D) (F₀ : F 1 = 1) (G₀ : G 1 = 1)
    (a : I) (w : List I)
    (vanish : ∀ l, l.length < (a :: w).length → D (word l) = 0) :
    deconcat (D (word (a :: w))) = D (word (a :: w)) ⊗ₜ[k] 1 + 1 ⊗ₜ[k] D (word (a :: w)) := by
  rw [rel.apply, deconcat_word, splits_ends]
  let V := fun p : List I × List I => word (k:=k) p.1 ⊗ₜ[k] word (k:=k) p.2
  let mid := ((BarCoderivation.middle a w).map V).sum
  have midDF : TensorProduct.map D F mid = 0 := by
    unfold mid
    rw [map_list_sum, List.map_map]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨⟨l,r⟩, hm, rfl⟩ := List.mem_map.mp hx
    rw [Function.comp_apply, TensorProduct.map_tmul, vanish _ (middle_lengths hm).1,
      TensorProduct.zero_tmul]
  have midGD : TensorProduct.map G D mid = 0 := by
    unfold mid
    rw [map_list_sum, List.map_map]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨⟨l,r⟩, hm, rfl⟩ := List.mem_map.mp hx
    rw [Function.comp_apply, TensorProduct.map_tmul, vanish _ (middle_lengths hm).2,
      TensorProduct.tmul_zero]
  simp only [List.map_cons, List.map_append, List.map_nil, List.sum_cons, List.sum_append,
    List.sum_nil, add_zero, word_nil, map_add]
  change TensorProduct.map D F (1 ⊗ₜ[k] word (a :: w)) +
      (TensorProduct.map D F mid + TensorProduct.map D F (word (a :: w) ⊗ₜ[k] 1)) +
      (TensorProduct.map G D (1 ⊗ₜ[k] word (a :: w)) +
      (TensorProduct.map G D mid + TensorProduct.map G D (word (a :: w) ⊗ₜ[k] 1))) = _
  have d₀ : D 1 = 0 := vanish [] (by simp)
  rw [midDF, midGD]
  simp [TensorProduct.map_tmul, F₀, G₀, d₀]


theorem primitive_letter (x : Words k J)
    (h : deconcat x = x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x) : x = letter (corestrict x) := by
  apply sub_eq_zero.mp
  apply primitive_detected
  · rw [map_sub,h,deconcat_letter,TensorProduct.sub_tmul,TensorProduct.tmul_sub]
    abel
  · rw [map_sub,← LinearMap.comp_apply corestrict letter,Model.corestrict_letter_id,
      LinearMap.id_apply,sub_self]

theorem relative_letter {F G D : Words k I →ₗ[k] Words k J}
    (rel : Relative F G D) (F₀ : F 1 = 1) (G₀ : G 1 = 1)
    {w : List I} (ne : w ≠ []) (vanish : Fil w.length D) :
    D (word w) = letter (corestrict (D (word w))) := by
  cases w with
  | nil => contradiction
  | cons a w => exact primitive_letter _ (relative_part rel F₀ G₀ a w vanish)

theorem expand_relative (f g : List I → Letters k J) :
    Relative (expand g) (expand f) (expand f - expand g) := by
  have cf : Coal (expand f) := expand_is_coalgebra f
  have cg : Coal (expand g) := expand_is_coalgebra g
  unfold Relative
  rw [LinearMap.comp_sub,cf,cg,← LinearMap.sub_comp]
  congr 1
  apply TensorProduct.ext'
  intro x y
  rw [LinearMap.sub_apply,LinearMap.add_apply,TensorProduct.map_tmul,TensorProduct.map_tmul,
    TensorProduct.map_tmul,TensorProduct.map_tmul,LinearMap.sub_apply,LinearMap.sub_apply,
    TensorProduct.sub_tmul,TensorProduct.tmul_sub]
  abel

theorem expand_change (f g : List I → Letters k J) (w : List I)
    (ne : w ≠ []) (eq : ∀ v : List I, v.length < w.length → f v = g v) :
    expand f (word w) - expand g (word w) = letter (f w - g w) := by
  let D := expand f - expand g
  have rel := expand_relative f g
  have one (v : List I) (nv : v ≠ []) (van : Fil v.length D) :
      D (word v) = letter (f v - g v) := by
    rw [relative_letter rel (expand_empty g) (expand_empty f) nv van]
    rw [LinearMap.sub_apply,map_sub,← LinearMap.comp_apply corestrict (expand f),
      ← LinearMap.comp_apply corestrict (expand g),corestrict_expand,corestrict_expand,
      taylor_word,taylor_word]
    cases v <;> first | contradiction | rfl
  have aux : ∀ n : ℕ, n ≤ w.length → Fil n D := by
    intro n
    induction n with
    | zero => intro _ _ hx; omega
    | succ n ih =>
      intro hn v hv
      have e : Fil n D := ih (by omega)
      by_cases nz : v = []
      · subst v
        rw [word_nil]
        exact sub_eq_zero.mpr ((expand_empty f).trans (expand_empty g).symm)
      rw [one v nz (e.mono (by omega)),eq v (by omega),sub_self,map_zero]
  exact one w ne (aux w.length le_rfl)

theorem expand_short (f g : List I → Letters k J) (n : ℕ)
    (eq : ∀ v : List I, v.length < n → f v = g v) : Fil n (expand f - expand g) := by
  intro w hw
  rw [LinearMap.sub_apply]
  by_cases ne : w = []
  · rw [ne,expand_empty,expand_empty,sub_self]
  rw [expand_change f g w ne (fun v hv => eq v (by omega)),eq w hw,sub_self,map_zero]

#print axioms relative_letter
#print axioms expand_change
end HigherReconstruction.HHBarMap.DGSide.Lift

