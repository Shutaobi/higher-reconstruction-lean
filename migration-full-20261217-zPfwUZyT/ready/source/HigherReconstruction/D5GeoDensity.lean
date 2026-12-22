import HigherReconstruction.D5GeoAffine

/-!
# Polynomial representatives on both sides at every jet order

The degree-zero term of t is split off *inside* the coefficient ring;
the remaining variables are handled by polynomial induction. On the
completed side we use the four explicit tails, so density does not
presuppose any completion comparison.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Affine
open GenericDoubleRoot Weyl Singular
variable {K : Type*} [Field K]

open MvPolynomial (X C)

theorem disk_density (n : ℕ) (a : Base K) :
    ∃ p : Four K, C a - incl p ∈ origin K ^ n := by
  induction n generalizing a with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    let r := PowerSeries.constantCoeff a
    obtain ⟨b,hb⟩ := (PowerSeries.X_dvd_iff (φ:=a - PowerSeries.C r)).mpr (by simp [r])
    obtain ⟨p,hp⟩ := ih b
    refine ⟨C r + X .t*p,?_⟩
    rw [map_add,incl_C,map_mul,incl_X,← sub_sub,← map_sub,hb,map_mul,coord,
      ← mul_sub,pow_succ']
    exact Ideal.mul_mem_mul (coord_mem .t) hp

theorem affine_density (n : ℕ) (u : Poly K) :
    ∃ p : Four K, u - incl p ∈ origin K ^ n := by
  induction u using MvPolynomial.induction_on with
  | C a => exact disk_density n a
  | add x y ih jh =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := jh
    exact ⟨p+q,by rw [map_add,add_sub_add_comm];exact Ideal.add_mem _ hp hq⟩
  | mul_X x j ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨p*X (var j),?_⟩
    rw [map_mul,incl_X,from_var,← sub_mul,mul_comm]
    exact Ideal.mul_mem_left _ _ hp

open OrdinaryFamilyJet

theorem formal_density (n : ℕ) (u : S K) :
    ∃ p : Four K, u - liftPoly p ∈ ordinary K ^ n := by
  induction n generalizing u with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    let a := MvPowerSeries.constantCoeff u
    let r := u - MvPowerSeries.C a
    have h0 : MvPowerSeries.constantCoeff r = 0 := by simp [r,a]
    choose p hp using fun j => ih (divideTail j r)
    have hs (j : V) :
        MvPowerSeries.X j * divideTail j r - liftPoly (X j * p j) ∈ ordinary K ^ (n+1) := by
      rw [map_mul,lift_X,← mul_sub,pow_succ']
      exact Ideal.mul_mem_mul (Ideal.subset_span ⟨j,rfl⟩) (hp j)
    refine ⟨C a + (X .t*p .t + X .y*p .y + X .z*p .z + X .x*p .x),?_⟩
    rw [map_add,lift_C,← sub_sub]
    change r - _ ∈ _
    rw [ordinary_coordinate_division r h0,map_add,map_add,map_add,add_sub_add_comm,
      add_sub_add_comm,add_sub_add_comm]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (hs .t) (hs .y)) (hs .z)) (hs .x)

end Affine

end HigherReconstruction.D5Contact.Formal.Geometry
