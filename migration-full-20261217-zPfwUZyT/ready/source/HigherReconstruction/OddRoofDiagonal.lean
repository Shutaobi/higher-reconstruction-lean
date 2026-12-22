import HigherReconstruction.OddRoofPeriod
/-! A finite-coordinate descent formula valid on homogeneous combinations
of arbitrary words, not just basis monomials. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

variable {A B : Type*}

theorem scaled_diagonal (F : Letters k (A × ℤ) →ₗ[k] Letters k B)
    (Z : Letters k A →ₗ[k] Letters k B) (c : kˣ)
    (h : ∀ (a : A) (i : ℤ), F (Finsupp.single (a,i) 1) = (c^i).val • Z (Finsupp.single a 1))
    (w : List (A × ℤ)) :
    diagonal F (word w) = (c^((w.map Prod.snd).sum)).val • diagonal Z (word (w.map Prod.fst)) := by
  induction w with
  | nil => rw [List.map_nil,List.map_nil,List.sum_nil,zpow_zero,show (1:kˣ).val=1 from rfl,
      one_smul,word_nil,word_nil,map_one,map_one]
  | cons x w ih =>
    obtain ⟨a,i⟩ := x
    have e (f : Letters k A →ₗ[k] Letters k B) (b : A) (u : List A) :
        diagonal f (word (b::u)) = BarTriangular.letter (f (Finsupp.single b 1)) * diagonal f (word u) := by
      rw [diagonal_word,diagonal_word,List.map_cons,List.prod_cons]
    have q : diagonal F (word ((a,i)::w)) =
        BarTriangular.letter (F (Finsupp.single (a,i) 1)) * diagonal F (word w) := by
      rw [diagonal_word,diagonal_word,List.map_cons,List.prod_cons]
    rw [q,h,map_smul,ih,List.map_cons,List.sum_cons,List.map_cons,e,
      smul_mul_assoc,mul_smul_comm,smul_smul,zpow_add]
    rfl

theorem diagonal_forget (w : List (A × ℤ)) :
    diagonal (forget (k:=k)) (word w) = word (w.map Prod.fst) := by
  have h := scaled_diagonal (k:=k) forget LinearMap.id (1:kˣ)
    (fun a i => by rw [forget_single,one_zpow,show (1:kˣ).val=1 from rfl,one_smul];rfl) w
  rwa [diagonal_id,AlgHom.id_apply,one_zpow,show (1:kˣ).val=1 from rfl,one_smul] at h

theorem lifted_taylor (g h : A → ℤ) (δ : ℤ) (F : Co k A)
    {n : ℤ} {y : Words k (A × ℤ)} (hy : y ∈ Homogeneous k (wt false g) n) :
    taylor (lift false g h δ F) y =
      move false h (n+δ) (taylor F (diagonal forget y)) := by
  let z := taylor (lift false g h δ F) -
    (move false h (n+δ)).comp ((taylor F).comp (diagonal forget).toLinearMap)
  have e : z y = 0 := by
    apply linear_kill z (P:=fun w => degree (wt false g) w = n) _ hy
    intro w hw
    simp only [z,LinearMap.sub_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
      diagonal_forget,taylor_word]
    cases w with
    | nil => simp
    | cons a w =>
      change lift false g h δ F (a::w) - move false h (n+δ) (F ((a::w).map Prod.fst)) = 0
      rw [lift,Unfold.even_sign,one_smul,hw,sub_self]
  exact sub_eq_zero.mp e

#print axioms scaled_diagonal
#print axioms diagonal_forget
#print axioms lifted_taylor
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
