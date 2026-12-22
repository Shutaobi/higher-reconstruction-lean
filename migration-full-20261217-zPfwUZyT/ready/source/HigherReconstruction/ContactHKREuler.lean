import HigherReconstruction.HHBarMonoEvenMul

/-! The period Euler field on the actual even exterior-Laurent basis,
with no choice of positive exponents. Its Leibniz identity is on the
whole algebra, not interpolated from a finitely truncated model. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open Finsupp

variable {k B : Type*} [Field k]

def expWeight : ((B × ℤ) →₀ k) →ₗ[k] ((B × ℤ) →₀ k) :=
  Finsupp.lsum k fun z => (z.2:k) • Finsupp.lsingle z

@[simp] theorem expWeight_single (z : B × ℤ) (a : k) :
    expWeight (single z a) = (z.2:k) • single z a := by
  rw [expWeight,lsum_single]
  rfl

theorem expWeight_apply (v : (B × ℤ) →₀ k) (z : B × ℤ) :
    expWeight v z = (z.2:k) * v z := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add,Finsupp.add_apply,Finsupp.add_apply,hv,hw,mul_add]
  | single i a =>
    rw [expWeight_single,Finsupp.smul_apply,smul_eq_mul]
    by_cases e : z = i
    · rw [e]
    · rw [single_eq_of_ne e,mul_zero,mul_zero]

theorem expWeight_shift (n : ℤ) (v : (B × ℤ) →₀ k) :
    expWeight (shift n v) = shift n (expWeight v) + (n:k) • shift n v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add,hv,hw,smul_add]; abel
  | single i a => simp [Int.cast_add,add_smul]

variable {I : Type*} [Fintype I] [DecidableEq I] [CharZero k]
variable (P : Palette k I)

def euler : Exterior k I →ₗ[k] Exterior k I :=
  P.basic.repr.symm.toLinearMap.comp (expWeight.comp P.basic.repr.toLinearMap)

@[simp] theorem euler_repr (x : Exterior k I) :
    P.basic.repr (euler P x) = expWeight (P.basic.repr x) :=
  P.basic.repr.apply_symm_apply _

@[simp] theorem euler_basis (z : P.S × ℤ) : euler P (P.basic z) = (z.2:k) • P.basic z := by
  apply P.basic.repr.injective
  rw [euler_repr,map_smul,P.basic.repr_self,expWeight_single]

theorem euler_plain_product (a b : P.S) : euler P (a.val*b.val) = 0 := by
  apply P.basic.repr.injective
  rw [map_zero,euler_repr]
  ext z
  rw [expWeight_apply,Finsupp.zero_apply]
  by_cases h : z ∈ (P.basic.repr (a.val*b.val)).support
  · rw [P.product_zero a b z h,Int.cast_zero,zero_mul]
  · rw [Finsupp.notMem_support_iff.mp h,mul_zero]

theorem euler_period (n : ℤ) (x : Exterior k I) :
    euler P (period k n • x) = period k n • euler P x + (n:k) • (period k n • x) := by
  apply P.basic.repr.injective
  have rhs : P.basic.repr ((n:k) • (period k n • x)) =
      (n:k) • P.basic.repr (period k n • x) := map_smul P.basic.repr (n:k) _
  rw [map_add,rhs,euler_repr,← P.shift_basic,expWeight_shift,
    ← P.shift_basic (i:=n) (euler P x),euler_repr]

theorem euler_basis_mul (a b : P.S × ℤ) :
    euler P (P.basic a * P.basic b) =
      euler P (P.basic a) * P.basic b + P.basic a * euler P (P.basic b) := by
  have H : P.basic a * P.basic b = period k (a.2+b.2) • (a.1.val*b.1.val) := by
    rw [P.basic_eq a,P.basic_eq b]
    change (period k a.2 • a.1.val) * (period k b.2 • b.1.val) = _
    rw [smul_mul_assoc,mul_smul_comm,← mul_smul,periods]
  rw [euler_basis,euler_basis,smul_mul_assoc,mul_smul_comm,← add_smul, H,
    euler_period,euler_plain_product,smul_zero,zero_add,Int.cast_add]

#print axioms euler_basis_mul
end HigherReconstruction.ContactFormal.HKR
