import HigherReconstruction.KYContinuous

/-!
# Adjoining auxiliary letters for arbitrary insertions into a cyclic derivative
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

def along (k : Type u) [Field k] (J K : Type u) [Fintype J] [Fintype K] :
    Free k J →ₐ[k] Free k (J ⊕ K) := rename k Sum.inl

def aux (k : Type u) [Field k] (J K : Type u) [Fintype J] [Fintype K] :
    Free k K →ₐ[k] Free k (J ⊕ K) := rename k Sum.inr

variable (f : Free k J →ₐ[k] Free k K)

def chooseImage : J ⊕ K → Free k K := Sum.elim (fun a => f (letter k a)) (letter k)

theorem choose_positive (a : J ⊕ K) : Van 1 (chooseImage f a) := by
  cases a with
  | inl a => exact positive f a
  | inr b => exact letter_order _ _

def collapse : Free k (J ⊕ K) →ₐ[k] Free k K := hom (choose_positive f)

theorem along_arrow (k : Type u) [Field k] (K : Type u) [Fintype K] (a : J) :
    along k J K (letter k a) = letter k (Sum.inl a) := rename_letter _ _ _

theorem collapse_left (x : Free k J) : collapse f (along k J K x) = f x := by
  have he : (collapse f).comp (along k J K) = f := by
    apply equal_on_letters
    intro a
    rw [AlgHom.comp_apply,along_arrow]
    exact hom_letter (choose_positive f) _
  exact DFunLike.congr_fun he x

theorem collapse_right (z : Free k K) : collapse f (aux k J K z) = z := by
  have he : (collapse f).comp (aux k J K) = AlgHom.id _ _ := by
    apply equal_on_letters
    intro a
    rw [AlgHom.comp_apply,aux,rename_letter]
    exact hom_letter (choose_positive f) _
  exact DFunLike.congr_fun he z

def E (i : J) (x : Free k J) (z : Free k K) : Free k K :=
  collapse f (D (Sum.inl i) (along k J K x) (aux k J K z))

theorem E_first (i : J) (x : Free k J) (z : Free k K)
    {n : ℕ} (hx : Van (n+1) x) : Van n (E f i x z) :=
  order_map (collapse f) (D_first _ _ _ (order_map _ hx))

theorem E_second (i : J) (x : Free k J) (z : Free k K)
    {n : ℕ} (hz : Van n z) : Van n (E f i x z) :=
  order_map (collapse f) (D_second _ _ _ (order_map _ hz))

#print axioms E_first
#print axioms E_second
#print axioms collapse_left
#print axioms collapse_right
end KY
end HigherReconstruction.PCDual.GZ.Jacobi
