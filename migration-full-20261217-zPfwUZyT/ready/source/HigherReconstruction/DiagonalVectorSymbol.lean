import HigherReconstruction.DiagonalVectorUnary

/-! # Only lengths one and two contribute to the differential of a unary field -/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalBar
variable {k A : Type*} [Field k] {g : A → ℤ} {p q : ℤ}
    {D : RawDG k g}
namespace Corrected
variable (a : L k A →ₗ[k] L k A)

theorem unary_long (g : A → ℤ) (D : RawDG k g) (w : List A) (hw : 3 ≤ w.length) :
    D.project (unary g a (word w)) = 0 := by
  rw [unary_marked,marked_word,map_list_sum,List.map_map]
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨⟨l,m,r⟩,hm,rfl⟩ := List.mem_map.mp hy
  obtain ⟨eq,_⟩ := mem_insertionSites.mp hm
  subst w
  simp only [Function.comp_apply,markAt,signOp_word,zero_mul,sign_zero,one_smul,LinearMap.id_apply]
  have hl : word (k:=k) l ∈ AtLeast k A l.length := supported_word le_rfl
  have hr : word (k:=k) r ∈ AtLeast k A r.length := supported_word le_rfl
  match m with
  | [] | _::_::_ => simp [single]
  | [i] =>
    rw [List.length_append,List.length_append,List.length_cons,List.length_nil] at hw
    exact D.project_long
      (atLeast_mono (atLeast_mul (atLeast_mul hl (atLeast_letter _)) hr) (by omega))

theorem unary_symbol (D : RawDG k g) (w : List A) :
    corestrict (D.bar.diff 0 (unary g a) (word w)) =
      D.project (unary g a (word w)) - a (D.m w) := by
  rw [AlgebraBar.diff_eq,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,LinearMap.comp_apply,sign_zero,one_smul,map_sub,unary_read]
  change D.project _ - a (D.project (word w)) = _
  rw [D.project_word]

theorem unary_product (D : RawDG k g) (ha : Preserves g a)
    (hm : ∀ x y, a (D.mul x y) = D.mul (a x) y + D.mul x (a y)) (i j : A) :
    corestrict (D.bar.diff 0 (unary g a) (word [i,j])) = 0 := by
  rw [unary_symbol,unary_two,map_add,D.project_front _ _ _ (ha (atom_grade g i)),
    D.project_back,RawDG.m,map_smul,hm,smul_add]
  exact sub_self _

#print axioms unary_long
#print axioms unary_symbol
#print axioms unary_product
end Corrected
end HigherReconstruction.Characteristic
end
