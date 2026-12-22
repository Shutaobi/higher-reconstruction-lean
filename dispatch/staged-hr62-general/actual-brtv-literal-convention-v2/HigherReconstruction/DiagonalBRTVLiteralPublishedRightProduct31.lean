import HigherReconstruction.DiagonalBRTVLiteralPublishedRightDifferential31

/-! The matching product and period signs in the printed BRTV
right-order convention, on actual literal endomorphism matrices.
The right-order product is first read with its Koszul interchange. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights FormalDiagonalHessian DiagonalCurved

theorem brtvRightToLeft_add_two31 {M : Type*} [AddCommGroup M] (n : ℤ) (x : M) :
    brtvRightToLeftSign31 (n+2) x = -brtvRightToLeftSign31 n x := by
  have h : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  have hh : (n+2)%4 = (n%4+2)%4 := by omega
  rcases h with h|h|h|h <;> simp [brtvRightToLeftSign31,hh,h]

theorem brtvRightToLeft_mul31 {M : Type*} [Ring M] (p q : ℤ) (x y : M) :
    brtvRightToLeftSign31 (p+q) (twist (p*q) (x*y)) =
      brtvRightToLeftSign31 p x * brtvRightToLeftSign31 q y := by
  have hp : p%4=0 ∨ p%4=1 ∨ p%4=2 ∨ p%4=3 := by omega
  have hq : q%4=0 ∨ q%4=1 ∨ q%4=2 ∨ q%4=3 := by omega
  have hsum : (p+q)%4 = (p%4+q%4)%4 := Int.add_emod _ _ _
  have hmul : (p*q)%2 = (p%2*(q%2))%2 := Int.mul_emod _ _ _
  have hp₂ : p%2 = (p%4)%2 := by omega
  have hq₂ : q%2 = (q%4)%2 := by omega
  rcases hp with hp|hp|hp|hp <;> rcases hq with hq|hq|hq|hq <;>
    simp [brtvRightToLeftSign31,twist,hsum,hmul,hp₂,hq₂,hp,hq]

universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A]
variable (φ : k →+* A) {f : A} {Q : Z2.Label f} {p q : ℤ}

theorem literalBRTVRightSign_endoMul31
    (x : ((Z2.literal φ f).dg.hom Q Q).X p) (y : ((Z2.literal φ f).dg.hom Q Q).X q) :
    Z2.raw φ ((Z2.literal φ f).dg.m (show p+q=p+q from rfl)
      (brtvRightToLeftSign31 p x) (brtvRightToLeftSign31 q y)) =
      brtvRightToLeftSign31 (p+q) (twist (p*q) (Z2.raw φ x * Z2.raw φ y)) := by
  rw [Z2.entry_mul,literalBRTVRightSign_raw31,literalBRTVRightSign_raw31]
  exact (brtvRightToLeft_mul31 p q (Z2.raw φ x) (Z2.raw φ y)).symm

variable {P : Periodic A}

theorem literalBRTVRightSign_period31 (V : Probe A P) [DecidableEq V.frame.idx] :
    brtvRightToLeftSign31 2 (matrix (period V (1:A))) = -(1 : Matrix V.frame.idx V.frame.idx A) := by
  rw [period_read,one_smul]
  rfl

#print axioms brtvRightToLeft_add_two31
#print axioms brtvRightToLeft_mul31
#print axioms literalBRTVRightSign_endoMul31
#print axioms literalBRTVRightSign_period31
end HigherReconstruction.PointRecovery.Morita.Z2
end
