import HigherReconstruction.HHBarCharPolar

/-! Supercommutators of arbitrary linear + contraction fields commute
in the graded sense even if their anticommutator has a nonzero scalar
term. This point matters in the square branch of §3.1. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Car
open CompletedDiagonalOperators
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem fields (a b : Module.Dual R V) (v w : V) :
    delta (factorization a v) (factorization b w) = scalar (b v + a w) := by
  change delta (factorization a v) (contract b + wedge w) = _
  rw [map_add,delta_contract,delta_wedge]
  exact (map_add (algebraMap R (Ops R V)) _ _).symm

theorem anticomm (a b : Module.Dual R V) (v w : V) (x : Ops R V) :
    delta (factorization a v) (delta (factorization b w) x) =
    -delta (factorization b w) (delta (factorization a v) x) := by
  have e := fields a b v w
  rw [delta_apply,factorization_odd,Point.negmul,sub_neg_eq_add] at e
  exact polar (factorization_odd a v) (factorization_odd b w) _ e x

theorem remove (a : Module.Dual R V) (v w : V) (x : Ops R V) :
    delta (factorization a v) (wedge w * x) =
      a w • x - wedge w * delta (factorization a v) x := by
  rw [delta_mul,delta_wedge,parity_wedge,scalar,Algebra.smul_def,Point.negmul,sub_eq_add_neg]

theorem independent (a : Module.Dual R V) (v w : V) (x : Ops R V) :
    delta (wedge w) (delta (factorization a v) x) =
    -delta (factorization a v) (delta (wedge w) x) := by
  have e := delta_wedge a v w
  rw [delta_apply,parity_wedge,Point.negmul,sub_neg_eq_add,add_comm] at e
  exact polar (parity_wedge w) (factorization_odd a v) _ e x

#print axioms anticomm
#print axioms remove
#print axioms independent
end HigherReconstruction.Characteristic.K.Car
