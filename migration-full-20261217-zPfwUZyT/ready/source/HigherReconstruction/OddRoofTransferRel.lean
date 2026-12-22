import HigherReconstruction.OddRoofAdjusted
/-! Signed relabelings and arbitrary coordinate equivalences:
conjugation is natural on actual full Taylor cochains, not just products. -/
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
namespace LinearRoof

variable {A B C D : Type*}
theorem diagonal_push (φ : A → B) (e : A → ℤ) (w : List A) :
    diagonal (push (k:=k) φ e) (word w) = koszulSign k (degree e w) • word (w.map φ) := by
  induction w with
  | nil => rw [diagonal_word,List.map_nil,List.prod_nil,show degree e [] = 0 from rfl,
      sign_zero,one_smul];rfl
  | cons i w ih =>
    rw [show i::w = [i]++w from rfl,word_append,map_mul,ih,
      diagonal_word,List.map_singleton,List.prod_singleton,push_single,one_mul,
      letter_single,smul_mul_assoc,mul_smul_comm,smul_smul,← koszulSign_add,
      ← word_append,List.map_append,List.map_singleton]
    simp only [BarTriangular.degree,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]

theorem rel_word {φ : A → B} {e : A → ℤ} {f : Co k A} {F : Co k B}
    (h : rel φ e 0 f F) (z : Words k A) :
    push φ e (taylor f z) = taylor F (diagonal (push φ e) z) := by
  have a : (push φ e).comp (taylor f) = (taylor F).comp (diagonal (push φ e)).toLinearMap := by
    apply HHBarMap.ext_word
    intro w
    rw [LinearMap.comp_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,diagonal_push,
      map_smul,taylor_word,taylor_word]
    cases w with
    | nil => simp
    | cons i w => simpa only [List.map_cons,zero_add] using h (i::w)
  exact LinearMap.congr_fun a z

theorem diagonal_natural (u : Letters k A ≃ₗ[k] Letters k C)
    (v : Letters k B ≃ₗ[k] Letters k D) {φ : A → B} {e : A → ℤ} {ψ : C → D} {d : C → ℤ}
    (hv : ∀ x, v (push φ e x) = push ψ d (u x)) (z : Words k A) :
    diagonal (push ψ d) (diagonal u.toLinearMap z) =
      diagonal v.toLinearMap (diagonal (push φ e) z) := by
  have h : v.toLinearMap.comp (push φ e) = (push ψ d).comp u.toLinearMap :=
    LinearMap.ext hv
  rw [← AlgHom.comp_apply,← AlgHom.comp_apply (diagonal v.toLinearMap),
    diagonal_comp,diagonal_comp,h]

theorem transfer_rel (u : Letters k A ≃ₗ[k] Letters k C)
    (v : Letters k B ≃ₗ[k] Letters k D) {φ : A → B} {e : A → ℤ} {ψ : C → D} {d : C → ℤ}
    (hv : ∀ x, v (push φ e x) = push ψ d (u x))
    {f : Co k C} {F : Co k D} (h : rel ψ d 0 f F) :
    rel φ e 0 (Unary.Taylor.transfer u f) (Unary.Taylor.transfer v F) := by
  intro w
  apply v.injective
  rw [hv,Unary.Taylor.transfer,Unary.Taylor.transfer,
    LinearEquiv.apply_symm_apply,map_smul,LinearEquiv.apply_symm_apply,rel_word h,
    diagonal_natural u v hv,diagonal_push,map_smul,map_smul,zero_add]

#print axioms diagonal_push
#print axioms rel_word
#print axioms diagonal_natural
#print axioms transfer_rel
end LinearRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
