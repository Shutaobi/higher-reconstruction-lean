import HigherReconstruction.HULaurent
import HigherReconstruction.HUInvert
import HigherReconstruction.HUApprox
import HigherReconstruction.D5GeoJetDescent

/-!
# The actual local ring along the singular section and all its finite generic jets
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



open Height.Prime FiniteQuotient.Recognition.Periodic
attribute [local instance] p_prime

abbrev ambient := loc (p c)
abbrev inclusion : S K →+* ambient c := into (p c)
abbrev extendedPrime : Ideal (ambient c) := (p c).map (inclusion c)

theorem denominators (s : (p c).primeCompl) : IsUnit (φ c s) :=
  (unit_iff c s).mpr s.property

def generic : ambient c →+* target K := IsLocalization.lift (denominators c)

theorem generic_on (f : S K) : generic c (inclusion c f) = φ c f :=
  IsLocalization.lift_eq (denominators c) f

theorem generic_strict (n : ℕ) (x : ambient c) :
    generic c x ∈ (m K)^n ↔ x ∈ (extendedPrime c)^n :=
  strict_lift (p c) (m K) (φ c) (denominators c) (φ_strict c) n x

theorem coeff_fraction (a : Generic K) :
    ∃ b : ambient c, generic c b = C a := by
  obtain ⟨⟨r,s⟩,h⟩ := IsLocalizedModule.surj (nonZeroDivisors (Base K))
    (Algebra.linearMap (Base K) (Generic K)) a
  have hs : ι K s * a = ι K r := by rw [ι,←Algebra.smul_def];exact h
  have hn : axis (s : Base K) ∉ p c := by
    rw [p,RingHom.mem_ker,Section.on_axis]
    exact nonZeroDivisors.ne_zero s.property
  let t : (p c).primeCompl := ⟨_,hn⟩
  obtain ⟨w,hw⟩ := (IsLocalization.map_units (ambient c) t).exists_right_inv
  change inclusion c (axis (s:Base K)) * w = 1 at hw
  refine ⟨w * inclusion c (axis r),?_⟩
  apply (denominators c t).mul_left_cancel
  change φ c (axis (s:Base K)) * _ = φ c (axis (s:Base K)) * _
  rw [←generic_on,←map_mul,←mul_assoc,hw,one_mul,generic_on,generic_on,φ_axis,φ_axis,
    ←map_mul,hs]

theorem coeff_variable (i : Axis) : ∃ b : ambient c, generic c b = X i := by
  cases i
  · exact ⟨inclusion c 𝕏,(generic_on c _).trans (φ_x c)⟩
  · exact ⟨inclusion c (relY c),(generic_on c _).trans (φ_y c)⟩
  · exact ⟨inclusion c (relZ c),(generic_on c _).trans (φ_z c)⟩

theorem recognizes : Jets.Recognizes (extendedPrime c) (m K) (generic c) :=
  ⟨generic_strict c,dense (generic c) (coeff_fraction c) (coeff_variable c)⟩

#print axioms denominators
#print axioms coeff_fraction
#print axioms recognizes

end HigherReconstruction.D5Contact.Formal.Geometry.GenericChart

