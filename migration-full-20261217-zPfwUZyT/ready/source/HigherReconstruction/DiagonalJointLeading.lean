import HigherReconstruction.HHBarCharTaylor
import HigherReconstruction.HHBarCharKernel

/-!
# The first nonvanishing arity of a relative coderivation lands in letters

The local endpoint calculation below is the private relat_primitive proof
of BarCoderivation, reproduced with its length hypothesis explicit. The
remaining arguments work on an arbitrary finite sum of words.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}
namespace Arity
variable {n m : ℕ} {D E G F : Words k A →ₗ[k] Words k B}

private theorem local_endpoint {F G D : Words k A →ₗ[k] Words k B}
    (rel : Relative F G D) (F₀ : F 1 = 1) (G₀ : G 1 = 1)
    (a : A) (w : List A)
    (vanish : ∀ l, l.length < (a :: w).length → D (word l) = 0) :
    deconcat (D (word (a :: w))) = D (word (a :: w)) ⊗ₜ[k] 1 + 1 ⊗ₜ[k] D (word (a :: w)) := by
  rw [rel.apply, deconcat_word, splits_ends]
  let V := fun p : List A × List A => word (k:=k) p.1 ⊗ₜ[k] word (k:=k) p.2
  let mid := ((middle a w).map V).sum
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


theorem leading (h : Relative F G D) (a : F 1 = 1) (b : G 1 = 1)
    (low : Fil n D) {x : Words k A} (hx : x ∈ Short k A (n+1)) :
    letter (corestrict (D x)) = D x := by
  change ((letter.comp corestrict).comp D) x = D x
  apply sub_eq_zero.mp
  rw [← LinearMap.sub_apply]
  refine linear_kill _ (P:=fun w => w.length < n+1) ?_ hx
  intro w hw
  rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply]
  apply sub_eq_zero.mpr
  apply primitive_letter
  cases w with
  | nil =>
    rw [word_nil,h.apply,deconcat_one,TensorProduct.map_tmul,TensorProduct.map_tmul,a,b]
  | cons c w =>
    apply local_endpoint h a b
    intro t ht
    exact low _ (by omega)

theorem detected (h : Relative F G D) (a : F 1 = 1) (b : G 1 = 1)
    (e : Fil n (corestrict.comp D)) : Fil n D := by
  induction n with
  | zero => exact fun w hw => False.elim (by omega)
  | succ n ih =>
    intro w hw
    have h₀ := ih (e.mono (Nat.le_succ n))
    rw [← leading h a b h₀ (word_short w hw),show corestrict (D (word w)) = 0 from e w hw,map_zero]

theorem form_detected {d : Op k A} (u : Form g p d) (e : Fil n (corestrict.comp d)) :
    Fil n d := detected u.2 rfl (signOp_one _ _) e

theorem form_leading {d : Op k A} (u : Form g p d) (low : Fil n d)
    {x : Words k A} (hx : x ∈ Short k A (n+1)) :
    letter (corestrict (d x)) = d x := leading u.2 rfl (signOp_one _ _) low hx

#print axioms leading
#print axioms detected
end Arity
end HigherReconstruction.Characteristic
end
