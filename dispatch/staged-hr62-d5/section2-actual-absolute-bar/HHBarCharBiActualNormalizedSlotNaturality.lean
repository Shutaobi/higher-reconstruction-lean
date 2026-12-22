import HigherReconstruction.HHBarCharBiActualNormalizedSlotProducts

/-! The normalized coefficient on an actual outside-letter cell has the
same two generator actions in any module for the original enveloping
algebra. The middle value is arbitrary, so it can be read from any
homogeneous cochain on the actual fixed-length middle words. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open DiagonalDGA DiagonalRight DiagonalTower DiagonalTensor DiagonalOrdinary
  DiagonalWeights FormalDiagonalHessian

universe u v
variable {k : Type u} [Field k] {I : Type v} [Fintype I]
variable {A : DiagonalDGA.Algebra.{u,max u v} k} {b : I → P k I}
variable {α : Morphism (RingHom.id k) A (ordinaryAlgebra b)}
variable {hi : ∀ n, Function.Injective (α.f.app n)}
variable (N : ModuleR (enveloped α hi).source) (p : ℤ)

def actualNormalizedSlotValue {s t r d q : ℤ}
    (h : s+t+r=q) (e : t+r=d)
    (z : (N.c ()).X (p+s)) (c : A.c.X t) (a : A.c.X r) :
    (N.c ()).X (p+q) :=
  twist (r*(s+t)) (N.act (X:=()) (Y:=()) (p+s) d (p+q) (by omega)
    (actualNormalizedSlotTensor e c a) z)

theorem actualNormalizedSlotValue_right {s t r d q u : ℤ}
    (h : s+t+r=q) (e : t+r=d)
    (z : (N.c ()).X (p+s)) (c : A.c.X t) (a : A.c.X r) (x : A.c.X u) :
    N.act (X:=()) (Y:=()) (p+q) u (p+(q+u)) (by omega) (actualAbsoluteRightSlot x)
      (actualNormalizedSlotValue N p h e z c a) =
    actualNormalizedSlotValue N p (show s+(t+u)+r=q+u by omega)
      (show (t+u)+r=d+u by omega) z (A.m rfl c x) a := by
  have ha : N.act (X:=()) (Y:=()) (p+q) u (p+(q+u)) (by omega)
      (actualAbsoluteRightSlot x)
      (N.act (X:=()) (Y:=()) (p+s) d (p+q) (by omega) (actualNormalizedSlotTensor e c a) z) =
      N.act (X:=()) (Y:=()) (p+s) (d+u) (p+(q+u)) (by omega)
        ((enveloped α hi).m rfl (actualNormalizedSlotTensor e c a) (actualAbsoluteRightSlot x)) z :=
    act_assoc (X:=()) (Y:=()) (Z:=()) N (by omega) (by omega) (by omega) z
      (actualNormalizedSlotTensor e c a) (actualAbsoluteRightSlot x)
  simp only [actualNormalizedSlotValue,twist_map]
  rw [ha,actualNormalizedSlotTensor_mul_right,twist_outer,← twist_sum]
  rw [show r*(s+t)+r*u=r*(s+(t+u)) by ring]

theorem actualNormalizedSlotValue_left {s t r d q u : ℤ}
    (h : s+t+r=q) (e : t+r=d)
    (z : (N.c ()).X (p+s)) (c : A.c.X t) (a : A.c.X r) (y : A.c.X u) :
    N.act (X:=()) (Y:=()) (p+q) u (p+(q+u)) (by omega) (actualAbsoluteLeftSlot y)
      (actualNormalizedSlotValue N p h e z c a) =
    twist (u*q) (actualNormalizedSlotValue N p (show s+t+(u+r)=q+u by omega)
      (show t+(u+r)=d+u by omega) z c (A.m rfl y a)) := by
  have ha : N.act (X:=()) (Y:=()) (p+q) u (p+(q+u)) (by omega)
      (actualAbsoluteLeftSlot y)
      (N.act (X:=()) (Y:=()) (p+s) d (p+q) (by omega) (actualNormalizedSlotTensor e c a) z) =
      N.act (X:=()) (Y:=()) (p+s) (d+u) (p+(q+u)) (by omega)
        ((enveloped α hi).m rfl (actualNormalizedSlotTensor e c a) (actualAbsoluteLeftSlot y)) z :=
    act_assoc (X:=()) (Y:=()) (Z:=()) N (by omega) (by omega) (by omega) z
      (actualNormalizedSlotTensor e c a) (actualAbsoluteLeftSlot y)
  simp only [actualNormalizedSlotValue,twist_map]
  rw [ha,actualNormalizedSlotTensor_mul_left,twist_outer,← twist_sum,← twist_sum]
  apply twist_same
  · rw [show u*q+(u+r)*(s+t)=r*(s+t)+r*u+2*(u*(s+t)) by rw [← h]; ring]
    omega
  · rfl

#print axioms actualNormalizedSlotValue_right
#print axioms actualNormalizedSlotValue_left
end HigherReconstruction.Characteristic.DiagonalBar
