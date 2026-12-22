import HigherReconstruction.PeifferNodeReflection

/-! # Substitution X ↦ X² by an elementary coefficient recurrence

No topology is used. Multiplicativity in coefficient n+2 follows from
the same assertion in coefficient n for the series after removing its
constant term; this also handles the two initial coefficients.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open PowerSeries
universe u
variable {k : Type u} [Field k]

variable {D : Type u} [CommRing D]

def double (p : PowerSeries D) : PowerSeries D :=
  mk fun n => if n % 2 = 0 then coeff (n/2) p else 0

theorem double_even (p : PowerSeries D) (n : ℕ) : coeff (2*n) (double p) = coeff n p := by
  rw [double,coeff_mk,if_pos (by omega),show 2*n/2=n by omega]

theorem double_odd (p : PowerSeries D) (n : ℕ) : coeff (2*n+1) (double p) = 0 := by
  rw [double,coeff_mk,if_neg (by omega)]

theorem parity (n : ℕ) : (∃ i, n=2*i) ∨ (∃ i, n=2*i+1) := by
  by_cases h : n%2=0
  · exact Or.inl ⟨n/2,by omega⟩
  · exact Or.inr ⟨n/2,by omega⟩

theorem double_const (x : D) : double (C x) = C x := by
  ext n : 1
  rcases parity n with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · simp only [double_even,coeff_C,show 2*i=0 ↔ i=0 by omega]
  · rw [double_odd,coeff_C,if_neg (by omega)]

theorem double_add (p q : PowerSeries D) : double (p+q) = double p+double q := by
  ext n : 1
  rcases parity n with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [map_add,double_even,double_even,double_even,map_add]
  · rw [map_add,double_odd,double_odd,double_odd,add_zero]

theorem double_C_mul (x : D) (q : PowerSeries D) :
    double (C x*q) = C x*double q := by
  ext n : 1
  rcases parity n with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [double_even,coeff_C_mul,coeff_C_mul,double_even]
  · rw [double_odd,coeff_C_mul,double_odd,mul_zero]

theorem double_X_mul (p : PowerSeries D) : double (X*p) = X*(X*double p) := by
  ext n : 1
  rcases parity n with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [double_even]
    cases i with
    | zero => rw [Nat.mul_zero,coeff_zero_X_mul,coeff_zero_X_mul]
    | succ i =>
      rw [show 2*(i+1)=2*i+1+1 by omega,coeff_succ_X_mul,coeff_succ_X_mul,
        coeff_succ_X_mul,double_even]
  · rw [double_odd,coeff_succ_X_mul]
    cases i with
    | zero => rw [Nat.mul_zero,coeff_zero_X_mul]
    | succ i => rw [show 2*(i+1)=2*i+1+1 by omega,coeff_succ_X_mul,double_odd]

theorem double_mul_coeff (q : PowerSeries D) (n : ℕ) (p : PowerSeries D) :
    coeff n (double (p*q)) = coeff n (double p * double q) := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    obtain ⟨u,x,h⟩ : ∃ u x, p=X*u+C x := ⟨_,_,eq_X_mul_shift_add_const p⟩
    rw [h,add_mul,mul_assoc,double_add,double_X_mul,double_C_mul,double_add,
      double_X_mul,double_const,add_mul,mul_assoc,mul_assoc,map_add,map_add]
    congr 1
    match n with
    | 0 => rw [coeff_zero_X_mul,coeff_zero_X_mul]
    | 1 => rw [coeff_succ_X_mul,coeff_succ_X_mul,coeff_zero_X_mul,coeff_zero_X_mul]
    | n+2 =>
      rw [coeff_succ_X_mul,coeff_succ_X_mul,coeff_succ_X_mul,coeff_succ_X_mul]
      exact ih n (by omega) u

def stretch (D : Type u) [CommRing D] : PowerSeries D →+* PowerSeries D where
  toFun := double
  map_zero' := by simpa only [map_zero] using double_const (0:D)
  map_one' := by simpa only [map_one] using double_const (1:D)
  map_add' := double_add
  map_mul' x y := PowerSeries.ext fun n => double_mul_coeff y n x

theorem stretch_X : stretch D X = X*X := by
  change double X = X*X
  simpa only [mul_one,show double (1:PowerSeries D) = 1 from map_one (stretch D)]
    using double_X_mul (1:PowerSeries D)

#print axioms stretch
end HigherReconstruction.ResidueDual.Node
