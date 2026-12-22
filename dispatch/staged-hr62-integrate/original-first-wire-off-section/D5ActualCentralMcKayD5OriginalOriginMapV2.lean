import D5ActualCentralMcKayD5OriginalUpperRead
import D5ActualCentralMcKayD5InvariantCofinal

/-! The inverse image of the actual x/u/z origin in the unchanged
original central presentation extends to the same ideal as the three
explicit invariant generators. This is the exact center-of-completion
check for the binary-dihedral model. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (C X)
open HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
universe u
variable (K : Type u) [Field K]

def originalD5CentralOriginBeforeQuotient : Ideal (Chart.Ring3 K) :=
  Ideal.span ({X Chart.Axis.x, X Chart.Axis.u, X Chart.Axis.z} : Set (Chart.Ring3 K))

theorem originalD5CentralOrigin_map_upper (i : K) :
    (originalD5CentralOriginBeforeQuotient K).map (originalD5McKayUpperAmbient K i).toRingHom =
      invariantOriginIdeal (X false : D5McKayUpperRing K) (X true) (C i) (C (1 / 2 : K)) := by
  rw [originalD5CentralOriginBeforeQuotient, invariantOriginIdeal, Ideal.map_span]
  congr 1
  ext q
  simp only [Set.image_insert_eq, Set.image_singleton, AlgHom.coe_toRingHom,
    originalD5McKayUpperAmbient_X, originalD5McKayUpperVar, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (hx | hz | hy)
    · exact Or.inl hx
    · exact Or.inr (Or.inr hz)
    · exact Or.inr (Or.inl hy)
  · rintro (hx | hy | hz)
    · exact Or.inl hx
    · exact Or.inr (Or.inr hy)
    · exact Or.inr (Or.inl hz)

variable [CharZero K]
theorem originalD5CentralOrigin_upper_cofinal (i : K) (hi : i ^ 2 = -1) :
    axisOriginIdeal (X false : D5McKayUpperRing K) (X true) ^ 24 ≤
      (originalD5CentralOriginBeforeQuotient K).map (originalD5McKayUpperAmbient K i).toRingHom ∧
    (originalD5CentralOriginBeforeQuotient K).map (originalD5McKayUpperAmbient K i).toRingHom ≤
      axisOriginIdeal (X false : D5McKayUpperRing K) (X true) := by
  let j : D5McKayUpperRing K := C i
  let h : D5McKayUpperRing K := C (1 / 2 : K)
  have hj : j ^ 2 = -1 := by
    change ((C i : D5McKayUpperRing K) ^ 2) = -1
    rw [← map_pow, hi, map_neg, map_one]
  have hhalf : (2 : K) * (1 / 2) = 1 := by norm_num
  have hn : (2 : D5McKayUpperRing K) * h = 1 := by
    have h' := congrArg (fun x : K => (C x : D5McKayUpperRing K)) hhalf
    simpa only [map_mul, map_ofNat, map_one] using h'
  rw [originalD5CentralOrigin_map_upper]
  exact ⟨axisOrigin_pow_le_invariantOrigin _ _ j h hj hn, invariantOrigin_le_axisOrigin _ _ j h⟩

#print axioms originalD5CentralOrigin_map_upper
#print axioms originalD5CentralOrigin_upper_cofinal
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
