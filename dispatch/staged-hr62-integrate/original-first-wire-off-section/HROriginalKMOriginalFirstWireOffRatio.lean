import D5GeoKMWireSideBaseChange

/-! The original one-variable side equations can be solved at either
of the two opposite principal opens. The only identity used in the
base ring is A C + B D = 0, the actual wire equation. -/

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.HROriginalFirstWireOffRatio

universe u
variable {R : Type u} [CommRing R]
variable (d : Side R) (z : R)

def sideRatioAtB : R := d.a * z
def sideRatioAtC : R := -(d.e * z)

theorem sideRatioAtB_A (hb : d.b * z = 1) :
    d.a - sideRatioAtB d z * d.b = 0 := by
  apply sub_eq_zero.mpr
  change d.a = (d.a * z) * d.b
  calc
    d.a = d.a * (d.b * z) := by rw [hb, mul_one]
    _ = _ := by ac_rfl

theorem sideRatioAtB_D (hb : d.b * z = 1) (h : d.a * d.c + d.b * d.e = 0) :
    sideRatioAtB d z * d.c + d.e = 0 := by
  have he : d.e = (d.b * d.e) * z := by
    calc
      d.e = d.e * (d.b * z) := by rw [hb, mul_one]
      _ = _ := by ac_rfl
  change (d.a * z) * d.c + d.e = 0
  calc
    _ = (d.a * d.c) * z + (d.b * d.e) * z :=
      congrArg₂ (· + ·) (by ac_rfl) he
    _ = (d.a * d.c + d.b * d.e) * z := (add_mul _ _ _).symm
    _ = 0 := by rw [h, zero_mul]

theorem sideRatioAtC_D (hc : d.c * z = 1) :
    sideRatioAtC d z * d.c + d.e = 0 := by
  have e : (d.e * z) * d.c = d.e * (d.c * z) := by ac_rfl
  change -(d.e * z) * d.c + d.e = 0
  rw [neg_mul, e, hc, mul_one, neg_add_cancel]

theorem sideRatioAtC_A (hc : d.c * z = 1) (h : d.a * d.c + d.b * d.e = 0) :
    d.a - sideRatioAtC d z * d.b = 0 := by
  have ha : d.a = (d.a * d.c) * z := by rw [mul_assoc, hc, mul_one]
  change d.a - -(d.e * z) * d.b = 0
  rw [neg_mul, sub_neg_eq_add]
  calc
    _ = (d.a * d.c) * z + (d.b * d.e) * z :=
      congrArg₂ (· + ·) ha (by ac_rfl)
    _ = (d.a * d.c + d.b * d.e) * z := (add_mul _ _ _).symm
    _ = 0 := by rw [h, zero_mul]

theorem wireRightCancelOfInverse {x y b z : R} (hb : b * z = 1) (h : x * b = y * b) :
    x = y := by
  calc
    x = (x * b) * z := by rw [mul_assoc, hb, mul_one]
    _ = (y * b) * z := congrArg (· * z) h
    _ = y := by rw [mul_assoc, hb, mul_one]

#print axioms sideRatioAtB_A
#print axioms sideRatioAtB_D
#print axioms sideRatioAtC_A
#print axioms sideRatioAtC_D
#print axioms wireRightCancelOfInverse

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.HROriginalFirstWireOffRatio
