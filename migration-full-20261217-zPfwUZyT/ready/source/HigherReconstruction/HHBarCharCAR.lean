import HigherReconstruction.HHBarCharPerturb
import HigherReconstruction.DiagonalMixedHom

/-! The odd adjoint anti-commutes with either end of the morphism
differential. The formulas do not require homogeneous arguments. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis
open CompletedDiagonalOperators DiagonalMixed
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {c p q : Ops R V}

theorem odd_swap (hc : parity c = -c) (hp : parity p = -p) (hq : parity q = -q)
    (h : delta c p = 0) (h' : delta c q = 0) (x : Ops R V) :
    mixed p q (delta c x) = -delta c (mixed p q x) := by
  apply eq_neg_of_add_eq_zero_left
  have he : mixed p q (delta c x) + delta c (mixed p q x) =
      delta c p * x - x * delta c q := by
    simp only [mixed_apply,delta_apply,map_sub,map_mul,hc,hp,hq,parity_twice,Point.negmul,
      Point.mulneg,sub_mul,mul_sub,mul_assoc]
    abel
  rw [he,h,h',zero_mul,mul_zero,sub_zero]

theorem contractions (a b : Module.Dual R V) (x : Ops R V) :
    delta (contract a) (delta (contract b) x) =
    -delta (contract b) (delta (contract a) x) := by
  have h : delta (contract b) (contract a) = 0 := by
    rw [delta_apply,parity_contract,Point.negmul,sub_neg_eq_add,contract_anticommutes]
  exact odd_swap (parity_contract b) (parity_contract a) (parity_contract a) h h x

theorem cc (a : Module.Dual R V) (x : Ops R V) :
    delta (contract a) (delta (contract a) x) = 0 :=
  delta_square_of_scalar _ _ (0:R) (parity_contract a)
    (by rw [contract_sq,scalar,map_zero])

theorem ca (a : Module.Dual R V) (v : V) (x : Ops R V) :
    delta (contract a) (wedge v * x) = a v • x - wedge v * delta (contract a) x := by
  rw [delta_mul,delta_apply,parity_wedge,Point.negmul,sub_neg_eq_add,basicCAR,scalar,
    Algebra.smul_def,Point.negmul,sub_eq_add_neg]

theorem da (p q : Ops R V) (v : V) (x : Ops R V) :
    mixed p q (wedge v * x) = delta p (wedge v) * x - wedge v * mixed p q x := by
  simp only [mixed_apply,delta_apply,map_mul,parity_wedge,Point.negmul,sub_mul,mul_sub,
    mul_assoc]
  abel

#print axioms odd_swap
#print axioms contractions
#print axioms ca
#print axioms da
end Axis
end HigherReconstruction.Characteristic.K
