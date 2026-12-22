import HigherReconstruction.OddRoofCovariance
/-! Linear transfer fixes the exact signed binary product, not merely
its cohomology class. In particular, transferring the correction and
correcting the transferred model give literally the same point. -/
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

section Transfer
variable {A B : Type*} (u : Letters k A ≃ₗ[k] Letters k B)

theorem transfer_add (f g : Co k B) :
    Unary.Taylor.transfer u (f+g) =
      Unary.Taylor.transfer u f + Unary.Taylor.transfer u g := by
  funext w
  simp only [Unary.Taylor.transfer,taylor_add,LinearMap.add_apply,map_add,Pi.add_apply]

theorem transfer_sub (f g : Co k B) :
    Unary.Taylor.transfer u (f-g) =
      Unary.Taylor.transfer u f - Unary.Taylor.transfer u g := by
  apply eq_sub_iff_add_eq.mpr
  rw [← transfer_add,sub_add_cancel]

theorem transfer_concentrated (f : Co k B) {n : ℕ} (h : ∀ w : List B, w.length ≠ n → f w = 0)
    (w : List A) (hw : w.length ≠ n) : Unary.Taylor.transfer u f w = 0 := by
  have h₀ : diagonal u.toLinearMap (word w) ∈ Supported k (fun z => z.length = w.length) := by
    rw [diagonal_word]
    exact product_length (fun a => u.toLinearMap (Finsupp.single a 1)) w
  have h₁ : taylor f (diagonal u.toLinearMap (word w)) = 0 := by
    refine linear_kill (taylor f) ?_ h₀
    intro z hz
    rw [taylor_word]
    match z with
    | [] => rfl
    | i::s => exact h _ (hz ▸ hw)
  rw [Unary.Taylor.transfer,h₁,map_zero]

end Transfer
variable {J : Type*} [Fintype J] [DecidableEq J] [CharZero k]
variable (L : Unary.Strict (oddWeights k I) (oddWeights k J))

variable (P : Palette k I) (R : Palette k J)
theorem even_binary (w : List (E P)) (h : w.length ≠ 2) : mu₀ P w = 0 := by
  match w with
  | [] | [_] | _::_::_::_ => rfl
  | [_,_] => exact (h rfl).elim

theorem odd_binary (w : List (E P)) (h : w.length ≠ 2) : mu₁ P w = 0 := by
  match w with
  | [] | [_] | _::_::_::_ => rfl
  | [_,_] => exact (h rfl).elim

theorem transfer_even_mu : Unary.Taylor.transfer (down L P R) (mu₀ R) = mu₀ P := by
  have ht : Unary.Taylor.Minimal R.evenFrame (mu₀ R) := ⟨fun _ => rfl,fun _ _ => rfl⟩
  have h := Unary.Taylor.transferred P.evenFrame R.evenFrame (downstairs L) ht
  funext w
  match w with
  | [i,j] => exact h.pair i j
  | [] | [_] | _::_::_::_ => exact transfer_concentrated _ _ (even_binary R) _ (by simp)

theorem transfer_odd_mu : Unary.Taylor.transfer (up L P R) (mu₁ R) = mu₁ P := by
  have ht : Unary.Taylor.Minimal R.oddFrame (mu₁ R) := ⟨fun _ => rfl,fun _ _ => rfl⟩
  have h := Unary.Taylor.transferred P.oddFrame R.oddFrame L ht
  funext w
  match w with
  | [i,j] => exact h.pair i j
  | [] | [_] | _::_::_::_ => exact transfer_concentrated _ _ (odd_binary R) _ (by simp)

variable (Y : Graph.Network R)

theorem transfer_even_point :
    Unary.Taylor.transfer (down L P R) (evenPoint R Y) = downOps L P R Y - mu₀ P := by
  rw [evenPoint,transfer_sub,transfer_even_mu]

theorem transfer_odd_point :
    Unary.Taylor.transfer (up L P R) (oddPoint R Y) = upOps L P R Y - mu₁ P := by
  rw [oddPoint,transfer_sub,transfer_odd_mu]

theorem transfer_points :
    restrict P (Unary.Taylor.transfer (up L P R) (oddPoint R Y)) =
      Unary.Taylor.transfer (down L P R) (evenPoint R Y) := by
  rw [transfer_odd_point,map_sub,transfer_literal,determined P (mu_base P),transfer_even_point]

#print axioms transfer_concentrated
#print axioms transfer_even_mu
#print axioms transfer_odd_mu
#print axioms transfer_points
end LinearRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
