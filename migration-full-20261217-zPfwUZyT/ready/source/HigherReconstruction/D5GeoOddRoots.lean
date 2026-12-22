import HigherReconstruction.D5GeoFoldMultiply
import HigherReconstruction.PeifferLocalSeries

/-! Unit square roots in K[[t]] by the coefficient recursion, and the
abstract passage from central scalar values to correction factors. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
universe u
variable {K : Type u} [Field K]

open ResidueDual
namespace SeriesRoot
open PowerSeries

variable (b : K) (f : O K)

def terms : ℕ → K
 | 0 => coeff 0 f / (2*b)
 | n+1 => (coeff (n+1) f - ∑ p ∈ (Finset.antidiagonal n).attach,
       terms p.val.1 * terms p.val.2) / (2*b)
termination_by n => n
decreasing_by
  all_goals
    have e := Finset.mem_antidiagonal.mp p.property
    omega

def tail : O K := mk (terms b f)

theorem recursion (hb : (2:K)*b ≠ 0) :
    C (2*b) * tail b f + X * (tail b f * tail b f) = f := by
  apply PowerSeries.ext
  rintro (_|n)
  · rw [map_add,coeff_C_mul,coeff_zero_eq_constantCoeff_apply (X * _),map_mul,
      constantCoeff_X,zero_mul,add_zero,tail,coeff_mk,terms,mul_div_cancel₀ _ hb]
  · rw [map_add,coeff_C_mul,coeff_succ_X_mul,coeff_mul]
    simp only [tail,coeff_mk]
    rw [terms,Finset.sum_attach (Finset.antidiagonal n)
      (fun p => terms b f p.1 * terms b f p.2)]
    rw [mul_div_cancel₀ _ hb,sub_add_cancel]

theorem square (hb : (2:K)*b ≠ 0) :
    (C b + X * tail b f)^2 = C (b^2) + X * f := by
  have h := recursion b f hb
  rw [map_mul,map_ofNat] at h
  rw [map_pow]
  calc
    _ = C b ^ 2 + X * (2 * C b * tail b f + X * (tail b f * tail b f)) := by ring
    _ = _ := by rw [h]

theorem root [CharZero K] (squares : ∀ x : K, ∃ y, y^2=x) (r : (O K)ˣ) :
    ∃ v : (O K)ˣ, v^2 = r := by
  obtain ⟨a,ha⟩ := squares (constantCoeff (r:O K))
  have h0 := (r.isUnit.map (constantCoeff (R:=K))).ne_zero
  have hn : a ≠ 0 := by
    intro h
    apply h0
    rw [← ha,h,zero_pow (by decide : 2 ≠ 0)]
  have hd : X ∣ (r:O K) - C (a^2) := by
    rw [X_dvd_iff,map_sub,constantCoeff_C,ha,sub_self]
  obtain ⟨z,hz⟩ := hd
  let y := C a + X * tail a z
  have hy : y^2 = (r:O K) := by
    unfold y
    rw [square a z (mul_ne_zero (by norm_num) hn),← hz,add_sub_cancel]
  have hu : IsUnit y := ResidueDual.Series.unit_of_nonzero _ (by
    rw [coeff_zero_eq_constantCoeff_apply]
    unfold y
    rw [map_add,map_mul,constantCoeff_C,constantCoeff_X,zero_mul,add_zero]
    exact hn)
  exact ⟨hu.unit,Units.ext (by rw [pow_two,Units.val_mul,hu.unit_spec,← pow_two,hy])⟩

end SeriesRoot

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
