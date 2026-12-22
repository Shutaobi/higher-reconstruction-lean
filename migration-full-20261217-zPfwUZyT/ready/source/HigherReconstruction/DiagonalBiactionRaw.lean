import HigherReconstruction.DiagonalSupertrace

/-!
# The two commuting dg actions on Y, including the opposite Koszul sign

The right operator of degree q multiplies after twisting the argument
by parity to the q-th power. Identities are proved on all elements,
not merely on homogeneous test vectors.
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
section
variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

def signOp (q : ℤ) : Module.End R (Ops R V) :=
  if q % 2 = 0 then LinearMap.id else parity.toLinearMap

theorem sign_apply (q : ℤ) (x : Ops R V) :
    signOp q x = if q % 2 = 0 then x else parity x := by
  unfold signOp
  split <;> rfl

theorem sign_mul (q : ℤ) (x y : Ops R V) :
    signOp q (x*y) = signOp q x * signOp q y := by
  rw [sign_apply,sign_apply,sign_apply]
  split
  · rfl
  · exact map_mul parity x y

theorem sign_sign (q r : ℤ) (x : Ops R V) :
    signOp q (signOp r x) = signOp (q+r) x := by
  rw [sign_apply,sign_apply,sign_apply]
  split <;> split <;> split <;> first | omega | rfl | exact parity_twice _

theorem left_d (p q a f : Ops R V) (n : ℤ) (ha : parity a = twist n a) :
    mixed p q (a*f) - twist n (a * mixed p q f) = delta p a * f := by
  rw [mixed_apply,mixed_apply,delta_apply,map_mul,ha]
  unfold twist
  split <;> apply LinearMap.ext <;> intro x <;>
    simp only [Module.End.mul_apply,LinearMap.sub_apply,LinearMap.neg_apply,map_sub] <;> abel

theorem right_d (p q c f : Ops R V) (n : ℤ) (hp : parity p = -p)
    (hq : parity q = -q) (hc : parity c = twist n c) :
    mixed p q (signOp n f * c) - twist n (signOp n (mixed p q f) * c) =
    signOp (n+1) f * delta q c := by
  rw [mixed_apply,mixed_apply,delta_apply,sign_apply,sign_apply,sign_apply,hc]
  by_cases h : n%2 = 0
  · have h' : (n+1)%2 ≠ 0 := by omega
    simp only [h,h',twist,if_true,if_false,map_mul,sub_mul,mul_sub,mul_assoc,hc]
    abel
  · have h' : (n+1)%2 = 0 := by omega
    simp only [h,h',twist,if_true,if_false,map_mul,map_sub,hp,hq,hc,parity_twice]
    apply LinearMap.ext
    intro x
    simp only [Module.End.mul_apply,LinearMap.sub_apply,LinearMap.neg_apply,map_neg,map_sub]
    abel
end

theorem sign_wt {A : Type*} [CommRing A] (q n : ℤ) {x : End A I} (h : wt n x) :
    wt n (signOp q x) := by
  rw [sign_apply]
  split
  · exact h
  · exact parity_wt _ _ h

theorem trace_switch {R : Type*} [CommRing R] (p x c : E R I)
    (q : ℤ) (hc : parity c = twist q c) :
    str R I (p * (signOp q x * c)) = str R I ((c * signOp q p) * x) := by
  rw [sign_apply,sign_apply,← mul_assoc]
  unfold twist at hc
  split
  · rw [str_cyclic',hc,if_pos (by assumption),mul_assoc]
  · rw [str_cyclic,map_mul parity,parity_twice,mul_assoc]

#print axioms left_d
#print axioms right_d
#print axioms trace_switch
end
end HigherReconstruction.DiagonalOrdinary
