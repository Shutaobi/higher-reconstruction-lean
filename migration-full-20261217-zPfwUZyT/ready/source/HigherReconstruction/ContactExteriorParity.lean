import HigherReconstruction.ContactExteriorDual
import HigherReconstruction.ContactOddLaurentHom

/-! The normalized odd-Laurent Hom differential, now on an unrestricted
family of actual coefficient vectors. Both kernel and cokernel are the
even coordinates by explicit projections; no argument from matching
dimensions or finite support is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.ExteriorAxis
open HigherReconstruction.ContactFormal.OddLaurent
universe u
variable {k V J : Type u} [Field k] [AddCommGroup V] [Module k V]

def familyD (deg : J → ℤ) : (J → V) →ₗ[k] (J → V) where
  toFun x j := (1-parity k (deg j)) • x j
  map_add' x y := by ext j; exact smul_add _ _ _
  map_smul' c x := by ext j; exact smul_comm _ _ _

def evenProj (deg : J → ℤ) : (J → V) →ₗ[k] (J → V) where
  toFun x j := if Even (deg j) then x j else 0
  map_add' x y := by ext j; by_cases h : Even (deg j) <;> simp [h]
  map_smul' c x := by ext j; by_cases h : Even (deg j) <;> simp [h]

def oddHalf (deg : J → ℤ) : (J → V) →ₗ[k] (J → V) where
  toFun x j := if Even (deg j) then 0 else (2:k)⁻¹ • x j
  map_add' x y := by ext j; by_cases h : Even (deg j) <;> simp [h,smul_add]
  map_smul' c x := by
    ext j
    by_cases h : Even (deg j)
    · simp [h]
    · simp only [if_neg h, Pi.smul_apply]
      exact smul_comm (2:k)⁻¹ c (x j)

@[simp] theorem familyD_at (deg : J → ℤ) (x : J → V) (j : J) :
    familyD (k:=k) deg x j = (1-parity k (deg j)) • x j := rfl

@[simp] theorem evenProj_at (deg : J → ℤ) (x : J → V) (j : J) :
    evenProj (k:=k) deg x j = if Even (deg j) then x j else 0 := rfl

@[simp] theorem oddHalf_at (deg : J → ℤ) (x : J → V) (j : J) :
    oddHalf (k:=k) deg x j = if Even (deg j) then 0 else (2:k)⁻¹ • x j := rfl

@[simp] theorem evenProj_square (deg : J → ℤ) (x : J → V) :
    evenProj (k:=k) deg (evenProj (k:=k) deg x) = evenProj (k:=k) deg x := by
  ext j
  by_cases h : Even (deg j) <;> simp [h]

theorem evenProj_boundary (deg : J → ℤ) (x : J → V) :
    evenProj (k:=k) deg (familyD (k:=k) deg x) = 0 := by
  ext j
  by_cases h : Even (deg j) <;> simp [h,parity,Even.neg_one_zpow]

theorem even_cycle (deg : J → ℤ) (x : J → V) :
    familyD (k:=k) deg (evenProj (k:=k) deg x) = 0 := by
  ext j
  by_cases h : Even (deg j) <;> simp [h,parity,Even.neg_one_zpow]

variable [CharZero k]

theorem divide_odd (deg : J → ℤ) (x : J → V) :
    familyD (k:=k) deg (oddHalf (k:=k) deg x) = x - evenProj (k:=k) deg x := by
  ext j
  by_cases h : Even (deg j)
  · simp [h]
  · have ho : Odd (deg j) := Int.not_even_iff_odd.mp h
    have h2 : (2:k) ≠ 0 := by norm_num
    have hp : 1-parity k (deg j) = 2 := by simp [parity,ho.neg_one_zpow]; ring
    simp [h,hp,smul_smul,h2]

theorem odd_exact (deg : J → ℤ) (x : J → V) :
    evenProj (k:=k) deg x = 0 ↔ ∃ y, familyD (k:=k) deg y = x := by
  constructor
  · intro h
    exact ⟨oddHalf (k:=k) deg x, by simp [divide_odd,h]⟩
  · rintro ⟨y,rfl⟩
    exact evenProj_boundary deg y

theorem even_kernel (deg : J → ℤ) (x : J → V) :
    familyD (k:=k) deg x = 0 ↔ evenProj (k:=k) deg x = x := by
  constructor
  · intro hx
    ext j
    by_cases h : Even (deg j)
    · simp [h]
    · have ho : Odd (deg j) := Int.not_even_iff_odd.mp h
      have hp : 1-parity k (deg j) = 2 := by simp [parity,ho.neg_one_zpow]; ring
      have hz := congrFun hx j
      rw [familyD_at,hp] at hz
      have e : x j = 0 := by
        have h2 : (2:k) ≠ 0 := by norm_num
        simpa [smul_smul,h2] using congrArg (fun z : V => (2:k)⁻¹ • z) hz
      simp [h,e]
  · intro h
    simpa [h] using (even_cycle (k:=k) deg x)

#print axioms divide_odd
#print axioms odd_exact
#print axioms even_kernel
end HigherReconstruction.ContactFormal.ExteriorAxis
