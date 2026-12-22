import HigherReconstruction.FND5
import HigherReconstruction.D5GeoPush

/-!
# Relative conormal coordinates of the formal singular section
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Local
open IsLocalRing Singular V Section Height
open MvPowerSeries (X C)
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)
local notation "𝕋" => (X t : S K)
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 4800
set_option maxHeartbeats 1500000



theorem deriv_rel (j : V) (hj : j ≠ t) :
    deriv j (relY c) = (if j=y then 1 else 0) ∧
    deriv j (relZ c) = (if j=z then 1 else 0) := by
  have h := RootConstants.all_roots (partialConstants (K:=K) j)
    (by change deriv j 𝕋 = 0; simp [deriv_X,hj]) c
  rw [roots_core] at h
  have d₁ : deriv j ((b1 C 𝕋 c)^2) = 0 :=
    (partialConstants j).pow_mem (h _ (by simp [orderedRoots])) 2
  have d₂ : deriv j (b3 C 𝕋 c * b4 C 𝕋 c * b5 C 𝕋 c) = 0 :=
    (partialConstants j).mul_mem
      ((partialConstants j).mul_mem (h _ (by simp [orderedRoots])) (h _ (by simp [orderedRoots])))
      (h _ (by simp [orderedRoots]))
  rw [relY,relZ,Leading.series_deriv_sub,Leading.series_deriv_sub,d₁,d₂,
    deriv_X,deriv_X,sub_zero,sub_zero]
  exact ⟨rfl,rfl⟩

theorem section_read (l m n : S K) (j : V) (hj : j ≠ t) :
    singSection c (deriv j (𝕏*l + relY c*m + relZ c*n)) =
      (if j=x then singSection c l else 0) +
      (if j=y then singSection c m else 0) +
      (if j=z then singSection c n else 0) := by
  obtain ⟨d₁,d₂⟩ := deriv_rel c j hj
  simp only [deriv_add,deriv_mul,deriv_X,d₁,d₂,map_add,map_mul,section_y,section_z,section_x_zero,
    zero_mul,add_zero]
  cases j <;> simp

#print axioms deriv_rel
#print axioms section_read

end HigherReconstruction.D5Contact.Formal.Geometry.Local

