import HigherReconstruction.SCForms
import HigherReconstruction.SCScale
import HigherReconstruction.SCRoot
import HigherReconstruction.SCQuadratic

/-!
# Brown–Wemyss normalization of the exceptional cubic and odd indexing
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Single
open HigherReconstruction.Moser
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)
open Chain Weights
open scoped Classical
variable {k J K : Type} [Field k]

def rawCubic (k : Type) [Field k] : Free k A := mono k [x,x,x] + mono k [x,y,y,y]
def rawOdd (k : Type) [Field k] (m : ℕ) : Free k A :=
  mono k [x,x,y] + mono k (List.replicate (2*m-1) y)

theorem odd_reindex (k : Type) [Field k] (m : ℕ) (h : 2 ≤ m) :
    1 ≤ m-1 ∧ rawOdd k m = odd k (m-1) := by
  refine ⟨by omega,?_⟩
  rw [rawOdd,odd,show 2*m-1=2*(m-1)+1 by omega]

def factors (a : k) (b : A) := if b then a else (a^3)⁻¹

variable [CharZero k]

theorem root_nonzero {a : k} (h : a^9 = 3) : a ≠ 0 := by
  intro e
  rw [e,zero_pow (by decide)] at h
  exact (Nat.cast_ne_zero.mpr (by decide : (3:ℕ) ≠ 0) : ((3:ℕ):k) ≠ 0) (by simpa using h.symm)

theorem factors_nonzero {a : k} (h : a^9 = 3) : ∀ i, factors a i ≠ 0 := by
  rintro (_|_)
  · exact inv_ne_zero (pow_ne_zero _ (root_nonzero h))
  · exact root_nonzero h

theorem cubic_scale {a : k} (h : a^9 = 3) :
    rescale (factors a) (factors_nonzero h) (rawCubic k) = cubic k := by
  rw [rawCubic,cubic,map_add,rescale_mono,rescale_mono]
  have h₁ : ([x,x,x].map (factors a)).prod = (3:k)⁻¹ := by
    change (a^3)⁻¹ * ((a^3)⁻¹ * ((a^3)⁻¹ * 1)) = _
    rw [mul_one,←mul_assoc,←pow_two,←pow_succ,inv_pow,←pow_mul,show 3*3=9 from rfl,h]
  have h₂ : ([x,y,y,y].map (factors a)).prod = 1 := by
    change (a^3)⁻¹ * (a * (a * (a * 1))) = _
    rw [mul_one,←mul_assoc a,←pow_two,←pow_succ,inv_mul_cancel₀ (pow_ne_zero _ (root_nonzero h))]
  rw [h₁,h₂,one_smul]

theorem normalize_cubic (nul : AffineNullstellensatz k) :
    Right (rawCubic k) (cubic k) := by
  obtain ⟨a,h⟩ := ninth_root nul
  apply right_mk (rescale (factors a) (factors_nonzero h))
  rw [cubic_scale h]
  intro n
  refine ⟨0,Submodule.zero_mem _,?_⟩
  intro w _
  rw [sub_self]

#print axioms odd_reindex
#print axioms cubic_scale
#print axioms normalize_cubic
end HigherReconstruction.PCDual.GZ.Jacobi.Single
