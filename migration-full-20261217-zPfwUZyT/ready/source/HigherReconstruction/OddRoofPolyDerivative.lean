import HigherReconstruction.OddRoofPolyPath
import HigherReconstruction.OddRoofPolyBlock
/-! Laurent and series support of the derivative in one Schouten
contraction. The Euler coordinate is the logarithmic derivative with
its actual negative sign. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000

open HigherReconstruction.FormalSeriesPartial

variable {d : ℤ} {p : Poly k I}

theorem Grade.mono (h : Grade d p) (s : Finset (Option I)) :
    p s = mon (exponent d s) ((p s) (exponent d s)) := by
  apply Finsupp.ext
  intro r
  by_cases hr : r = exponent d s
  · subst r
    exact Finsupp.single_eq_same.symm
  rw [show (mon (exponent d s) ((p s) (exponent d s))) r = 0 from
    Finsupp.single_eq_of_ne hr]
  by_contra hn
  have := h s r hn
  unfold deg at this
  unfold exponent at hr
  omega

theorem la_neg (x : La k I) : -1*x = -x := neg_one_mul x

theorem sign_mon (n : ℕ) (r : ℤ) (x : MvPowerSeries I k) :
    (-1 : La k I)^n * mon r x = mon r ((-1 : MvPowerSeries I k)^n*x) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_mul,one_mul]
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc,ih,la_neg,neg_one_mul]
    exact (map_neg (Finsupp.lsingle r : MvPowerSeries I k →ₗ[k] La k I) _).symm

theorem sign_coeff (n : ℕ) (e : I →₀ ℕ) (x : MvPowerSeries I k) :
    coeff e ((-1 : MvPowerSeries I k)^n*x) = (-1 : k)^n*coeff e x := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_mul,one_mul]
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc,neg_one_mul,neg_one_mul,map_neg,ih]

variable [DecidableEq I]

def DD (i : Option I) (r : ℤ) (x : MvPowerSeries I k) : MvPowerSeries I k :=
  match i with
  | none => -((r : MvPowerSeries I k)*x)
  | some j => coordDeriv (R:=k) j x

theorem derivative_mon (i : Option I) (r : ℤ) (x : MvPowerSeries I k) :
    applyCoordinate i (mon r x) = mon r (DD i r x) := by
  cases i with
  | none =>
    rw [applyCoordinate,LinearMap.neg_apply,uEuler_mon,DD]
    exact (map_neg (Finsupp.lsingle r : MvPowerSeries I k →ₗ[k] La k I) _).symm
  | some j => exact dx_mon j r x

def bumpOf : Option I → (I →₀ ℕ)
  | none => 0
  | some j => bump j

def loss : Option I → ℤ
  | none => 0
  | some _ => 1

omit [DecidableEq I] in
theorem loss_eq (i : Option I) : ((bumpOf i).degree : ℤ) = loss i := by
  cases i <;> simp [bumpOf,bump,loss]

theorem derivative_nonzero (i : Option I) (r : ℤ) (x : MvPowerSeries I k) (e : I →₀ ℕ)
    (h : coeff e (DD i r x) ≠ 0) : coeff (e + bumpOf i) x ≠ 0 := by
  cases i with
  | some j =>
    rw [DD,coeff_partial] at h
    exact right_ne_zero_of_mul h
  | none =>
    rw [DD,← zsmul_eq_mul,map_neg,map_zsmul] at h
    rw [bumpOf,add_zero]
    intro he
    exact h (by rw [he,smul_zero,neg_zero])

theorem nonzero_pair (x y : MvPowerSeries I k) (e : I →₀ ℕ) (h : coeff e (x*y) ≠ 0) :
    ∃ i j, i + j = e ∧ coeff i x ≠ 0 ∧ coeff j y ≠ 0 := by
  rw [coeff_mul] at h
  obtain ⟨z,hz,u⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨z.1,z.2,Finset.mem_antidiagonal.mp hz,left_ne_zero_of_mul u,right_ne_zero_of_mul u⟩

#print axioms Grade.mono
#print axioms sign_mon
#print axioms sign_coeff
#print axioms derivative_mon
#print axioms loss_eq
#print axioms derivative_nonzero
#print axioms nonzero_pair
end HigherReconstruction.OddRoof.DiscChart.Weight
