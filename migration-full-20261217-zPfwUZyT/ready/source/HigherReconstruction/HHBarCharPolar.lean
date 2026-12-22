import HigherReconstruction.HHBarCharCAR

/-! Polarize the identity for the square of an odd supercommutator.
Its two summands need not commute: a scalar anticommutator suffices.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Car
open CompletedDiagonalOperators
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {c a b x y : Ops R V}


theorem polar (ha : parity a = -a) (hb : parity b = -b) (r : R)
    (e : a*b + b*a = scalar r) (z : Ops R V) :
    delta a (delta b z) = -delta b (delta a z) := by
  apply eq_neg_of_add_eq_zero_left
  calc
    _ = (a*b+b*a)*z - z*(a*b+b*a) := by
      simp only [delta_apply,map_sub,map_mul,ha,hb,parity_twice,Point.negmul,Point.mulneg,
        add_mul,mul_add,mul_assoc]
      abel
    _ = 0 := by rw [e,scalar,Algebra.commutes,sub_self]

theorem lower_lower (v w : V) (x : Ops R V) :
    delta (wedge v) (delta (wedge w) x) = -delta (wedge w) (delta (wedge v) x) :=
  polar (parity_wedge v) (parity_wedge w) 0
    (by rw [wedge_anticommutes,scalar,map_zero]) _

theorem lower_sq (v : V) (x : Ops R V) :
    delta (wedge v) (delta (wedge v) x) = 0 :=
  delta_square_of_scalar _ _ (0:R) (parity_wedge v)
    (by rw [wedge_sq,scalar,map_zero])

theorem lower_cut (v : V) (f : Module.Dual R V) (x : Ops R V) :
    delta (wedge v) (delta (contract f) x) = -delta (contract f) (delta (wedge v) x) :=
  polar (parity_wedge v) (parity_contract f) (f v) (by rw [add_comm,basicCAR]) _

theorem lower_left (v : V) (f : Module.Dual R V) (x : Ops R V) :
    delta (wedge v) (contract f * x) = f v • x - contract f * delta (wedge v) x := by
  rw [delta_mul,delta_apply,parity_contract,Point.negmul,sub_neg_eq_add,add_comm (wedge v * contract f),basicCAR,
    scalar,Algebra.smul_def,Point.negmul,sub_eq_add_neg]

theorem lower_closed (ha : parity a = -a) (hb : parity b = -b)
    (h : delta a b = 0) : delta b a = 0 := by
  rw [delta_apply,hb,Point.negmul,sub_neg_eq_add] at h
  rw [delta_apply,ha,Point.negmul,sub_neg_eq_add,add_comm,h]

theorem flip (ha : parity a = -a) (h : delta a x = 0) : delta a (parity x) = 0 := by
  rw [delta_apply,sub_eq_zero] at h
  have e := congrArg parity h
  rw [map_mul,map_mul,parity_twice,ha,Point.negmul,Point.mulneg,neg_inj] at e
  rw [delta_apply,parity_twice,e,sub_self]

#print axioms polar
#print axioms lower_left
#print axioms flip
end HigherReconstruction.Characteristic.K.Car
