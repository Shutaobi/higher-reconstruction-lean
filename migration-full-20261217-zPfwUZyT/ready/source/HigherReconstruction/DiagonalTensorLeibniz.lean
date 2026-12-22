import HigherReconstruction.DiagonalTensorAssoc

/-!
# Leibniz on the actual enveloping tensor

The two right-factor differentials appear in reverse order after
multiplication. Both the interchange and opposite signs are checked
before bilinear extension to arbitrary finite sums.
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
open DiagonalTensor
variable (b : I → P k I) {p q n : ℤ}
variable (e : p+q=n) (i : Place p) (j : Place q)

theorem simple_diff (x : (ordinaryK b).X i.p) (y : (ordinaryK b).X i.q) :
    (absolute b).d p (simple b i x y) = simple b i.l ((ordinaryK b).d i.p x) y +
      twist i.p (simple b i.r x ((ordinaryK b).d i.q y)) :=
  diff_pure (ordinaryK b) (ordinaryK b) i x y

theorem twist_plus {M : Type*} [AddCommGroup M] (r : ℤ) (x y : M) :
    twist r (x+y) = twist r x + twist r y := by
  unfold twist
  split <;> abel

theorem twist_same {M : Type*} [AddCommGroup M] {r s : ℤ} {x y : M}
    (hr : r%2=s%2) (h : x=y) : twist r x = twist s y := by
  rw [twist,twist,h,hr]

theorem twist_eval {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    (n : ℤ) (f : M →ₗ[k] N) (x : M) : twist n f x = twist n (f x) := by
  unfold twist
  split <;> rfl

theorem forward_sign (a b c q : ℤ) :
    (b*q + (a+c))%2 = (a+b+(c+b*(q+1)))%2 := by
  rw [show a+b+(c+b*(q+1))=b*q+(a+c)+b*2 by ring,Int.add_mul_emod_self_right]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 90000 in
theorem absolute_leibniz_cell (x : (ordinaryK b).X i.p) (y : (ordinaryK b).X i.q)
    (z : (ordinaryK b).X j.p) (w : (ordinaryK b).X j.q) :
    (absolute b).d n (absoluteMul b e (simple b i x y) (simple b j z w)) =
    absoluteMul b (show p+1+q=n+1 by omega) ((absolute b).d p (simple b i x y)) (simple b j z w) +
    twist p (absoluteMul b (show p+(q+1)=n+1 by omega) (simple b i x y) ((absolute b).d q (simple b j z w))) := by
  rw [absoluteMul_simple,twist_map,simple_diff,simple_diff,simple_diff]
  erw [ordinary_leibniz b rfl x z,ordinary_leibniz b rfl w y]
  simp only [map_add,LinearMap.add_apply,twist_eval,twist_map,absoluteMul_simple,twist_plus,
    ← twist_sum]
  conv_rhs => rw [add_add_add_comm]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · exact twist_same rfl (simple_congr b (by simp only [Place.l,placeProd]; omega) rfl rfl)
    · apply twist_same
      · have ht := forward_sign i.p i.q 0 q
        rw [zero_add,add_zero,i.sum] at ht
        exact ht
      · exact simple_congr b (add_assoc i.p j.p 1) rfl rfl
  · rw [add_comm (_ : (absolute b).X (n+1)) _]
    apply congrArg₂ (· + ·)
    · apply twist_same
      · change (i.q*q + (i.p+j.p+j.q))%2 = (i.p+(i.q+1)*q)%2
        rw [add_assoc i.p,j.sum]
        congr 1
        ring
      · exact simple_congr b rfl rfl rfl
    · apply twist_same
      · have ht := forward_sign i.p i.q j.p q
        rw [i.sum] at ht
        exact ht
      · exact simple_congr b rfl rfl rfl

set_option maxHeartbeats 640000 in
theorem absolute_leibniz (x : (absolute b).X p) (y : (absolute b).X q) :
    (absolute b).d n (absoluteMul b e x y) =
    absoluteMul b (show p+1+q=n+1 by omega) ((absolute b).d p x) y +
    twist p (absoluteMul b (show p+(q+1)=n+1 by omega) x ((absolute b).d q y)) := by
  induction x using induction_space (ordinaryK b) (ordinaryK b) with
  | zero => simp [twist]
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,twist_plus,hx,hz]; abel
  | basic i a c =>
    induction y using induction_space (ordinaryK b) (ordinaryK b) with
    | zero => simp [twist]
    | add y z hy hz => simp only [map_add,twist_plus,hy,hz]; abel
    | basic j u v => exact absolute_leibniz_cell b e i j a c u v

#print axioms absolute_leibniz_cell
#print axioms absolute_leibniz
end
end HigherReconstruction.DiagonalOrdinary
