import HigherReconstruction.HUOrder
import HigherReconstruction.D5GeoDrop

/-!
# Arbitrary finite generic jets come from the ordinary localization
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.GenericChart
open IsLocalRing Singular V Section Chart GenericDoubleRoot
open scoped Classical
open MvPowerSeries (X C coeff constantCoeff)
universe u
variable {K : Type u} [Field K] (c : K)
local notation "𝕋" => (X t : S K)
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 4800
set_option maxHeartbeats 1500000



variable {A R : Type*} [CommRing A] [CommRing R]

theorem dense (f : A →+* Ring3 R) (const : ∀ a, ∃ x, f x = C a)
    (var : ∀ i, ∃ x, f x = X i)
    (n : ℕ) (b : Ring3 R) : ∃ a : A, b - f a ∈ (vars R)^n := by
  induction n generalizing b with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := const (constantCoeff b)
    let w := b - f a
    have hw : constantCoeff w = 0 := by simp [w,ha]
    have step (i : Axis) :
        ∃ t : A, X i * divideTail i w - f t ∈ (vars R)^(n+1) := by
      obtain ⟨z,hz⟩ := var i
      obtain ⟨s,hs⟩ := ih (divideTail i w)
      exact ⟨z*s,by rw [map_mul,hz,←mul_sub,pow_succ'];exact Ideal.mul_mem_mul (coord i) hs⟩
    obtain ⟨r,hr⟩ := step .u
    obtain ⟨s,hs⟩ := step .z
    obtain ⟨t,ht⟩ := step .x
    refine ⟨a+(r+s+t),?_⟩
    have h := Ideal.add_mem _ (Ideal.add_mem _ hr hs) ht
    rw [←add_sub_add_comm] at h
    rw [←add_sub_add_comm] at h
    rw [map_add,map_add,map_add,←sub_sub]
    change w - _ ∈ _
    rwa [← ordinary_coordinate_division w hw] at h

#print axioms dense

end HigherReconstruction.D5Contact.Formal.Geometry.GenericChart

