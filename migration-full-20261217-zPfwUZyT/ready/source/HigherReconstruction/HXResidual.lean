import HigherReconstruction.HULaurent
import HigherReconstruction.D5GeoTranslated

/-!
# The only leading coefficient needed for the residual cubic square root
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.GenericChart
open GenericDoubleRoot Chart Singular
universe u v
variable {K : Type u} [Field K] [CharZero K] {L : Type v} [Field L]
set_option maxRecDepth 4200
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000



open PowerSeries (C X constantCoeff)
variable (c : K)
omit [CharZero K]

/-- The coefficient left by the exact t² factor, including c. -/
def unitPart (a b d e f : ℤ) : Base K :=
  arcCore C X a + C c*X^5*((arcCore C X b*arcCore C X d)*(arcCore C X e*arcCore C X f))

theorem unitPart_head (a b d e f : ℤ) :
    constantCoeff (unitPart c a b d e f) = (a:K) := by
  simp [unitPart,arcCore]

def residual (a b d e : Base K) := (a^2-b^2)*(a^2-d^2)*(a^2-e^2)

def tailUnit : Base K := residual (unitPart c 1 (-1) 2 3 4)
    (unitPart c 2 1 (-1) 3 4) (unitPart c 3 1 (-1) 2 4) (unitPart c 4 1 (-1) 2 3)

theorem tail_head : constantCoeff (tailUnit c) = -360 := by
  simp only [tailUnit,residual,map_mul,map_sub,map_pow,unitPart_head]
  norm_num

theorem residual_scale (a b d e : Base K) :
    residual (X^2*a) (X^2*b) (X^2*d) (X^2*e) = X^12 * residual a b d e := by
  unfold residual
  ring

theorem punctured :
    (A c - B c)*(A c - D c)*(A c - E c) = ι K (X^12 * tailUnit c) := by
  rw [tailUnit,←residual_scale,residual,map_mul,map_mul,map_sub,map_sub,map_sub]
  rfl

theorem constant_residual (σ : Generic K →+* L) :
    constantCoeff (R σ c) = σ (ι K (X^12 * tailUnit c)) := by
  rw [←punctured]
  simp [R,Y]

#print axioms tail_head
#print axioms punctured
#print axioms constant_residual

end HigherReconstruction.D5Contact.Formal.Geometry.GenericChart

