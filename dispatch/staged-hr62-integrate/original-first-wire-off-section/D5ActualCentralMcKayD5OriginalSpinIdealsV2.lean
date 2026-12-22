import D5ActualCentralMcKayD5OriginalSpinRead

/-! Exact *extension* of the two original central spin ideals
along the original formal invariant reader. No scalar torsion,
contraction of ideals, or geometric vertex identification is inferred
from extension of ideals alone. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (C X)
open HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
universe u

private theorem span_two_scaled_eq {S : Type u} [CommRing S]
    (x y u v invu invv : S) (hu : invu * u = 1) (hv : invv * v = 1) :
    Ideal.span ({u * x, v * y} : Set S) = Ideal.span ({x, y} : Set S) := by
  let I := Ideal.span ({u * x, v * y} : Set S)
  let J := Ideal.span ({x, y} : Set S)
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact J.mul_mem_left _ (Ideal.subset_span (by simp))
    · exact J.mul_mem_left _ (Ideal.subset_span (by simp))
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hzx | hzy
    · rw [hzx]
      have hm : u * x ∈ I := Ideal.subset_span (by simp)
      have h := I.mul_mem_left invu hm
      rw [← mul_assoc, hu, one_mul] at h
      exact h
    · rw [hzy]
      have hm : v * y ∈ I := Ideal.subset_span (by simp)
      have h := I.mul_mem_left invv hm
      rw [← mul_assoc, hv, one_mul] at h
      exact h

variable (K : Type u) [Field K] {i : K}

local notation "Q" => OriginalD5DuValRing K
local notation "B" => D5McKayUpperRing K
local notation "a" => (X false : D5McKayUpperRing K)
local notation "b" => (X true : D5McKayUpperRing K)
local notation "j" => (C i : D5McKayUpperRing K)
local notation "h" => (C (1 / 2 : K) : D5McKayUpperRing K)
local notation "q" => Ideal.Quotient.mk (originalD5DuValIdeal K)

def originalD5SpinPlusIdeal : Ideal Q :=
  Ideal.span ({q (X Chart.Axis.z), originalD5SpinPlusGenerator K i} : Set Q)

def originalD5SpinMinusIdeal : Ideal Q :=
  Ideal.span ({q (X Chart.Axis.z), originalD5SpinMinusGenerator K i} : Set Q)

variable [CharZero K] (hi : i ^ 2 = -1)
local notation "f" => originalD5DuValMcKayRead K i hi

private theorem spinIdeal_unit_half : (2 : B) * h = 1 := by
  have h' := congrArg (fun x : K => (C x : B))
    (show (2 : K) * (1 / 2) = 1 by norm_num)
  simpa only [map_mul, map_ofNat, map_one] using h'

include hi in
private theorem spinIdeal_unit_ihalf : ((-(2 : B)) * j) * (j * h) = 1 := by
  have s : j ^ 2 = (-1 : B) := by rw [← map_pow, hi, map_neg, map_one]
  calc
    _ = -((2 : B) * h) * j ^ 2 := by ring
    _ = _ := by rw [spinIdeal_unit_half K, s]; ring

theorem originalD5SpinPlusIdeal_map_formal :
    (originalD5SpinPlusIdeal K (i := i)).map f =
      Ideal.span ({spinPlus a b j * spinMinus a b j,
        (a * b) * spinPlus a b j ^ 2} : Set B) := by
  rw [originalD5SpinPlusIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    originalD5DuValMcKayRead_z_spin_product K i hi, originalD5DuValMcKayRead_spinPlus K i hi,
    mul_assoc h]
  exact span_two_scaled_eq _ _ _ _ (-(2 : B) * j) 2
    (spinIdeal_unit_ihalf K hi) (spinIdeal_unit_half K)

theorem originalD5SpinMinusIdeal_map_formal :
    (originalD5SpinMinusIdeal K (i := i)).map f =
      Ideal.span ({spinPlus a b j * spinMinus a b j,
        (a * b) * spinMinus a b j ^ 2} : Set B) := by
  rw [originalD5SpinMinusIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    originalD5DuValMcKayRead_z_spin_product K i hi, originalD5DuValMcKayRead_spinMinus K i hi,
    mul_assoc h]
  exact span_two_scaled_eq _ _ _ _ (-(2 : B) * j) 2
    (spinIdeal_unit_ihalf K hi) (spinIdeal_unit_half K)

#print axioms originalD5SpinPlusIdeal_map_formal
#print axioms originalD5SpinMinusIdeal_map_formal
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
