import HigherReconstruction.KYSum

/-!
# The value on an auxiliary insertion depends only on its image
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

namespace KY
open Chain Substitution
variable {K L : Type u} [Fintype J] [Fintype K] [Fintype L]

variable (f : Free k J →ₐ[k] Free k K) (i : J)

theorem depends (x : Free k J) (u v : Free k (J ⊕ K)) (he : collapse f u = collapse f v) :
    collapse f (D (Sum.inl i) (along k J K x) u) =
    collapse f (D (Sum.inl i) (along k J K x) v) := by
  let P (y : Free k J) := ∀ a b, collapse f a = collapse f b →
    collapse f (D (Sum.inl i) (along k J K y) a) =
    collapse f (D (Sum.inl i) (along k J K y) b)
  refine series_induction P ?_ ?_ ?_ ?_ ?_ x u v he
  · intro a b _
    rw [map_one,D_one,D_one]
  · intro y z hy hz a b h
    rw [map_add,D_add₁,D_add₁,map_add,map_add,hy a b h,hz a b h]
  · intro r y hy a b h
    rw [map_smul,D_smul₁,D_smul₁,map_smul,map_smul,hy a b h]
  · intro j y hy a b h
    rw [map_mul,along_arrow,D_prepend,D_prepend,map_add,map_add]
    congr 1
    · split <;> simp only [map_mul,h]
    · apply hy
      rw [map_mul,map_mul,h]
  · intro y hy a b h
    have hcont (z : Free k (J ⊕ K)) (s t : Free k J) (n : ℕ) (hs : Van (n+1) (s-t)) :
        Van n (collapse f (D (Sum.inl i) (along k J K s) z) -
          collapse f (D (Sum.inl i) (along k J K t) z)) := by
      rw [←map_sub,←D_sub₁,←map_sub]
      exact order_map _ (D_first _ _ _ (order_map _ hs))
    refine extend_eq (f:=fun s => collapse f (D (Sum.inl i) (along k J K s) a))
      (g:=fun s => collapse f (D (Sum.inl i) (along k J K s) b)) (hcont a) (hcont b) y ?_
    intro n
    obtain ⟨z,hz,hv⟩ := hy n
    exact ⟨z,hz a b h,hv⟩

theorem inserted (x : Free k J) (u : Free k (J ⊕ K)) :
    collapse f (D (Sum.inl i) (along k J K x) u) = E f i x (collapse f u) :=
  depends f i x _ _ (collapse_right f _).symm

theorem E_product (x y : Free k J) (z : Free k K) :
    E f i (x*y) z = E f i x (f y*z) + E f i y (z*f x) := by
  rw [E,map_mul,D_product,map_add,inserted,inserted,map_mul,map_mul,collapse_left,
    collapse_left,collapse_right]

theorem E_letter (a : J) (z : Free k K) : E f i (letter k a) z = if i=a then z else 0 := by
  rw [E,along_arrow,D_letter]
  by_cases h : i=a <;> simp [h,collapse_right]

theorem E_prepend (a : J) (x : Free k J) (z : Free k K) :
    E f i (letter k a * x) z = (if i=a then f x * z else 0) + E f i x (z*f (letter k a)) := by
  rw [E_product,E_letter]

#print axioms E_product
#print axioms E_prepend
end KY
end HigherReconstruction.PCDual.GZ.Jacobi
