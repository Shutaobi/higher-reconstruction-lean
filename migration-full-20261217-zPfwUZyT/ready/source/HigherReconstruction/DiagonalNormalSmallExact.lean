import HigherReconstruction.DiagonalNormalPeriod
import HigherReconstruction.DiagonalNormalAnti
import HigherReconstruction.DiagonalNormalPositive
import HigherReconstruction.DiagonalNormalBalance
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.FormalDiagonalHessian
namespace Small
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

open HigherReconstruction.Characteristic

abbrev coordU (k I : Type) [Field k] (n : ℤ) :=
  algebraMap (Periodic k) (Exterior k I) (period k n)

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem coordU_mul (a b : ℤ) :
    coordU k I a * coordU k I b = coordU k I (a+b) := by
  rw [coordU,coordU,coordU,← map_mul,periods]

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem coordU_zero : coordU k I 0 = 1 := map_one (algebraMap (Periodic k) (Exterior k I))

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem coordU_inv : coordU k I (-1) * coordU k I 1 = 1 := by
  rw [coordU_mul,neg_add_cancel,coordU_zero]

variable {W : Type} [AddCommGroup W] [Module k W]
  {f : Exterior k I →ₗ[k] Exterior k I →ₗ[k] W}

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem balance_period (h : Balanced f (coordU k I 1)) (d : ℤ) :
    Balanced f (coordU k I d) := by
  have g := h.inverse coordU_inv (by rw [coordU_mul,add_neg_cancel,coordU_zero])
  have w (n : ℕ) : Balanced f (coordU k I n) ∧ Balanced f (coordU k I (-(n:ℤ))) := by
    induction n with
    | zero => simp only [Nat.cast_zero,neg_zero,coordU_zero];exact ⟨Balanced.one,Balanced.one⟩
    | succ n ih =>
      rw [Nat.cast_succ,neg_add,← coordU_mul,← coordU_mul]
      exact ⟨ih.1.mul h,ih.2.mul g⟩
  cases d with
  | ofNat n => exact (w n).1
  | negSucc n => exact (w (n+1)).2

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem balance_scalar (h : Balanced f (coordU k I 1)) (r : Periodic k) :
    Balanced f (algebraMap (Periodic k) _ r) := by
  refine AddMonoidAlgebra.induction_linear (p:=fun s => 
    Balanced f (algebraMap (Periodic k) _ s)) r ?_ ?_ ?_
  · dsimp only; rw [map_zero];exact Balanced.zero
  · intro x y hx hy;rw [map_add];exact hx.add hy
  · intro d a
    have ha : AddMonoidAlgebra.single d a = a • period k d := by
      rw [period,AddMonoidAlgebra.smul_single,smul_eq_mul,mul_one]
    rw [ha,Algebra.algebraMap_eq_smul_one,smul_assoc,
      ← Algebra.algebraMap_eq_smul_one]
    exact Balanced.smul _ (balance_period h d)

omit [CharZero k] in
theorem balance_all (h : ∀ c, Balanced f (axis k c)) (z : Exterior k I) :
    Balanced f z := by
  refine Residual.axes (R:=Periodic k) (I:=I) (Balanced f) Balanced.one ?_ ?_ ?_ z
  · exact fun _ _ => Balanced.add
  · intro r x hx;rw [Algebra.smul_def];exact (balance_scalar (h none) r).mul hx
  · intro i x hx;exact (h (some i)).mul hx

theorem actual_period : Function.Injective (coeff (evenBar k I).sign (axis k none) 1) :=
  Pieces.period_inj _ (u:=coordU k I 1) (even_axis none) coordU_inv

theorem positive (z : ModuleAt k I (n+1)) : derivative k I n z = 0 ↔
    ∃ w, derivative k I (n+1) w = z :=
  exact_positive _ _ (fun i => (contraction k i).rTensor _) actual_anti
    derivative_square actual_period z

theorem at_zero (z : ModuleAt k I 0) : mult 0 z = 0 ↔ ∃ w, derivative k I 0 w = z := by
  constructor
  · intro hz
    refine balance_kernel (evenBar k I).sign (axis k) (balance_all ?_) z hz
    exact balance_gen _ _ (fun a => by rw [sign_ext,sign_ext,CliffordAlgebra.involute_involute])
  · rintro ⟨w,rfl⟩;exact derivative_kernel w

omit [CharZero k] [DecidableEq I] in
theorem mult_surjective : Function.Surjective (mult (k:=k) (A:=Exterior k I) (I:=I) 0) :=
  fun a => ⟨single (Cell.blank I) a 1,by rw [mult_apply,mul_one]⟩

#print axioms balance_all
#print axioms actual_period
#print axioms positive
#print axioms at_zero
#print axioms mult_surjective
end Small
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
