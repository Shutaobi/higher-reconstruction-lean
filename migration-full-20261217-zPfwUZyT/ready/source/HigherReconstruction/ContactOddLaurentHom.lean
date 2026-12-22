import HigherReconstruction.ContactOddLaurentDiagonal
import Mathlib.Tactic.FieldSimp

/-! Evaluate the degree-resolved bimodule Hom of the odd Laurent
diagonal. The two factors are kept graded, so the right action
and the graded-linear map signs both appear. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.OddLaurent

open Finsupp HigherReconstruction.AbsoluteFixture
variable {k : Type*} [Field k]

def actSign (k : Type*) [Field k] (p : Pair) (m : ℤ) : k :=
  (-1:k)^(p.2*m)

theorem act_sign_assoc (p q : Pair) (m : ℤ) :
    actSign k q m * actSign k p (q.1+q.2+m) =
      pairMulSign k p q * actSign k (p+q) m := by
  unfold actSign pairMulSign
  rw [← zpow_add₀ (by norm_num : (-1:k) ≠ 0), ← zpow_add₀ (by norm_num : (-1:k) ≠ 0)]
  congr 1
  simp only [Prod.snd_add]
  ring

def homogeneousEval (d : ℤ) (p : Pair) (c : k) : k :=
  (-1:k)^(d*(p.1+p.2)) * actSign k p d * c

def rawDifferential (d : ℤ) (c : k) : k :=
  homogeneousEval d (1,0) c - homogeneousEval d (0,1) c

def parity (k : Type*) [Field k] (d : ℤ) : k := (-1:k)^d

theorem parity_sq (d : ℤ) : parity k d * parity k d = 1 := by
  unfold parity
  rw [← zpow_add₀ (by norm_num : (-1:k) ≠ 0)]
  exact (show Even (d+d) from ⟨d,rfl⟩).neg_one_zpow

theorem rawD_formula (d : ℤ) (c : k) :
    rawDifferential d c = ((parity k d) * (1-parity k d)) * c := by
  simp [rawDifferential,homogeneousEval,actSign,parity]
  ring

def normalizedD (d : ℤ) : Module.End k k :=
  (1-parity k d) • LinearMap.id

theorem normalize (d : ℤ) (c : k) :
    parity k d * rawDifferential d c = normalizedD d c := by
  rw [rawD_formula]
  change _ = (1-parity k d)*c
  rw [← mul_assoc,← mul_assoc,parity_sq,one_mul]

theorem normalized_even (d : ℤ) (h : Even d) : normalizedD (k:=k) d = 0 := by
  unfold normalizedD parity
  rw [h.neg_one_zpow,sub_self,zero_smul]

theorem normalized_odd (d : ℤ) (h : Odd d) : normalizedD (k:=k) d = (2:k) • LinearMap.id := by
  unfold normalizedD parity
  rw [h.neg_one_zpow]
  congr 1
  ring

theorem odd_kernel_zero [CharZero k] (d : ℤ) (h : Odd d) :
    LinearMap.ker (normalizedD (k:=k) d) = ⊥ := by
  rw [normalized_odd d h]
  ext y
  rw [LinearMap.mem_ker,Submodule.mem_bot]
  change (2:k)*y = 0 ↔ y = 0
  constructor
  · intro h; exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  · intro h; subst y; simp

theorem odd_cokernel_zero [CharZero k] (d : ℤ) (h : Odd d) :
    LinearMap.range (normalizedD (k:=k) d) = ⊤ := by
  rw [normalized_odd d h]
  apply LinearMap.range_eq_top.mpr
  intro y
  refine ⟨y / 2,?_⟩
  change (2:k)*(y/2) = y
  field_simp

theorem even_kernel_full (d : ℤ) (h : Even d) :
    LinearMap.ker (normalizedD (k:=k) d) = ⊤ := by rw [normalized_even d h,LinearMap.ker_zero]

theorem even_cokernel_full (d : ℤ) (h : Even d) :
    LinearMap.range (normalizedD (k:=k) d) = ⊥ := by rw [normalized_even d h,LinearMap.range_zero]

/-- Odd homogeneous derivations are killed by the actual graded inner
commutator: the image of q is c, using the inner generator (c/2) q^(d). -/
theorem odd_inner [CharZero k] (d : ℤ) (h : Odd d) (c : k) :
    normalizedD d (c/2) = c := by
  rw [normalized_odd d h]
  change (2:k)*(c/2) = c
  field_simp

#print axioms act_sign_assoc
#print axioms normalize
#print axioms odd_kernel_zero
#print axioms odd_cokernel_zero
#print axioms odd_inner
end HigherReconstruction.ContactFormal.OddLaurent
