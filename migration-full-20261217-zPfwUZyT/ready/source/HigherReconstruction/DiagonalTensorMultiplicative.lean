import HigherReconstruction.DiagonalTensorProduct
import HigherReconstruction.DiagonalTensorSign
import HigherReconstruction.DiagonalTensorQuasi

/-!
# The checked α is unital and multiplicative on the whole algebraic tensor
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi
variable {F : P k I} {b : I → P k I} (hb : Splits F b)
open DiagonalTensor Side
open DiagonalPoint DiagonalResidue

variable {p q n : ℤ} (e : p+q=n)

theorem alpha_simple (i : Place n) (x : (ordinaryK b).X i.p) (y : (ordinaryK b).X i.q) :
    (alpha hb).app n (simple b i x y) = cell hb i x y := alpha_pure hb _ _ _

def unitL : (Lk hb).X 0 := ⟨LinearMap.id,by
  intro m f h
  rw [add_zero]
  exact h⟩

theorem alpha_one :
    (alpha hb).app 0 (absoluteUnit b) = unitL hb := by
  rw [absoluteUnit,alpha_simple]
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  rw [cell_apply]
  change first.push k I 1 * (signOp 0 f * second.push k I 1) = f
  rw [map_one,map_one,one_mul,mul_one,sign_apply,if_pos (by decide : (0 : ℤ)%2 = 0)]

theorem compose_apply (x : (Lk hb).X p) (y : (Lk hb).X q) (f : End (Coeff k I) I) :
    (compose hb p q n e x y).val f = x.val (y.val f) := rfl

theorem twist_apply (r : ℤ) (x : (Lk hb).X p) (f : End (Coeff k I) I) :
    (twist r x).val f = twist r (x.val f) := by
  unfold twist
  split <;> rfl

set_option maxHeartbeats 720000 in
set_option synthInstance.maxHeartbeats 96000 in
theorem cell_product (i : Place p) (j : Place q) (x : (ordinaryK b).X i.p)
    (y : (ordinaryK b).X i.q) (z : (ordinaryK b).X j.p) (w : (ordinaryK b).X j.q) :
    twist (i.q*q) (cell hb (placeProd e i j) (ordinaryMul b rfl x z) (ordinaryMul b rfl w y)) =
    compose hb p q n e (cell hb i x y) (cell hb j z w) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  rw [compose_apply,cell_apply,cell_apply,twist_apply,cell_apply,
    ordinaryMul_apply,ordinaryMul_apply,(first.push k I).map_mul,(second.push k I).map_mul]
  have hz := parity_twist j.p (first.push k I z.val) (first.push_wt z.property)
  have hw := parity_twist j.q (second.push k I w.val) (second.push_wt w.property)
  rw [compose_raw _ _ _ _ _ hz hw,j.sum]
  rfl

set_option maxHeartbeats 520000 in
theorem alpha_mul (x : (absolute b).X p) (y : (absolute b).X q) :
    (alpha hb).app n (absoluteMul b e x y) =
    compose hb p q n e ((alpha hb).app p x) ((alpha hb).app q y) := by
  induction x using induction_space (ordinaryK b) (ordinaryK b) with
  | zero => simp
  | add x z hx hz => rw [map_add,LinearMap.add_apply,map_add,hx,hz,map_add,map_add,LinearMap.add_apply]
  | basic i x z =>
    induction y using induction_space (ordinaryK b) (ordinaryK b) with
    | zero => simp
    | add y w hy hw => rw [map_add,map_add,hy,hw,map_add,map_add]
    | basic j y w =>
      rw [absoluteMul_simple,twist_map,alpha_simple,alpha_simple,alpha_simple]
      exact cell_product hb e i j x z y w

#print axioms alpha_one
#print axioms cell_product
#print axioms alpha_mul
end
end HigherReconstruction.DiagonalOrdinary
