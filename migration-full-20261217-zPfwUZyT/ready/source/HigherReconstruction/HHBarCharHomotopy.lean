import HigherReconstruction.HHBarCharPartial

/-!
# §2.4: explicit null-homotopies for coordinate powers

Rather than inferring vanishing from a nilpotent ideal in an
unspecified quotient, we give the telescoping homotopy in End(K_t)
over the original base. No scalar specialization is taken.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.Point
open HigherReconstruction.CompletedDiagonalOperators

variable {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (e : I → Module.Dual R V)

variable {D X Y W h : Ops R V}

def telescope (X Y h : Ops R V) : ℕ → Ops R V
  | 0 => 0
  | m+1 => X * telescope X Y h m + h * Y^m

theorem closed_powers (hy : delta D Y = 0) (n : ℕ) : delta D (Y^n) = 0 := by
  induction n with
  | zero => rw [pow_zero,delta_apply,map_one,one_mul,mul_one,sub_self]
  | succ n ih => rw [pow_succ,delta_mul,ih,hy,zero_mul,mul_zero,zero_add]

theorem telescope_boundary (hx : delta D X = 0) (even : parity X = X)
    (hy : delta D Y = 0) (eh : delta D h = X-Y) (n : ℕ) :
    delta D (telescope X Y h n) = X^n - Y^n := by
  induction n with
  | zero => rw [telescope,pow_zero,pow_zero,sub_self,map_zero]
  | succ n ih =>
    rw [telescope,map_add,delta_mul,delta_mul,hx,even,ih,eh,closed_powers hy,
      zero_mul,zero_add,mul_zero,add_zero,mul_sub,sub_mul,pow_succ',pow_succ']
    abel

theorem boundary_power (r : R) (sq : ∀ z, delta D (delta D z) = 0)
    (eh : delta D h = scalar r - Y) (n : ℕ) (nilp : Y^n = 0) :
    delta D (telescope (scalar r) Y h n) = scalar (r^n) := by
  have hy := sq h
  rw [eh,map_sub,delta_scalar,zero_sub,neg_eq_zero] at hy
  have even : parity (scalar r : Ops R V) = scalar r := parity.commutes r
  rw [telescope_boundary (delta_scalar D r) even hy eh,nilp,sub_zero,scalar,scalar,map_pow]

variable [Fintype I]

/-- One uniform choice n = floor(r/2)+1 suffices, r the number
of omitted variables. The homotopy is an explicit algebraic sum. -/
theorem nullhomotopy (a : Module.Dual R V) (v x : V) (om : ∀ i, e i v = 0)
    (two : IsUnit (2:R)) (hw : W ∈ E e 3) (odd : parity W = -W) (t : R)
    (n : ℕ) (large : Fintype.card I < n*2) :
    delta (factorization a v + t • W)
      (telescope (scalar (a x)) (-(t • partialOp x W)) (wedge x) n) =
      scalar ((a x)^n) := by
  have sq := (factorization_twist e a v om two hw odd t).2.2
  exact boundary_power _ sq (by rw [sub_neg_eq_add,coordinate a v x odd])
    n (partial_nil e x hw t n large)

theorem uniform_power (a : Module.Dual R V) (v : V) (om : ∀ i, e i v = 0)
    (two : IsUnit (2:R)) (hw : W ∈ E e 3) (odd : parity W = -W) (t : R)
    (x : V) : ∃ z, delta (factorization a v + t • W) z =
      scalar ((a x)^(Fintype.card I/2+1)) :=
  ⟨_,nullhomotopy e a v x om two hw odd t _ (by omega)⟩

#print axioms telescope_boundary
#print axioms nullhomotopy
#print axioms uniform_power
end HigherReconstruction.Characteristic.Point
