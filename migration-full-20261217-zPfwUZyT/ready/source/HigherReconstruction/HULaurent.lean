import HigherReconstruction.HUCoords
import HigherReconstruction.HUOrder
import HigherReconstruction.D5GeoSupport

/-!
# Generic coefficient inclusion is strict for transverse jets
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



abbrev p : Ideal (S K) := RingHom.ker (singSection c)
theorem p_prime : (p c).IsPrime := RingHom.ker_isPrime _
attribute [local instance] p_prime

theorem chart_ideal : (p c).map (chart c).toRingHom = vars (Base K) := by
  have h : p c = (vars (Base K)).comap (chart c).toRingHom := by
    ext f
    rw [p,RingHom.mem_ker,Ideal.mem_comap,vars_iff]
    change _ ↔ constantCoeff (chart c f) = 0
    rw [head]
  rw [h,Ideal.map_comap_of_surjective (chart c).toRingHom (chart c).surjective]

theorem chart_strict (n : ℕ) (f : S K) :
    chart c f ∈ (vars (Base K))^n ↔ f ∈ (p c)^n := by
  rw [←chart_ideal c,←Ideal.map_pow,Ideal.mem_map_iff_of_surjective (chart c).toRingHom (chart c).surjective]
  exact ⟨fun ⟨a,ha,e⟩ => (chart c).injective e ▸ ha,fun h => ⟨_,h,rfl⟩⟩

abbrev ι (K : Type u) [Field K] := algebraMap (Base K) (Generic K)
abbrev target (K : Type u) [Field K] := Ring3 (Generic K)
abbrev m (K : Type u) [Field K] : Ideal (target K) := vars (Generic K)

def φ : S K →+* target K := (MvPowerSeries.map (ι K)).comp (chart c).toRingHom

theorem inject_ι : Function.Injective (ι K) := IsFractionRing.injective _ _

theorem value (f : S K) : φ c f = MvPowerSeries.map (ι K) (chart c f) := rfl

theorem head_value (f : S K) : constantCoeff (φ c f) = ι K (singSection c f) := by
  rw [value,MvPowerSeries.constantCoeff_map,head]

theorem unit_iff (f : S K) : IsUnit (φ c f) ↔ f ∉ p c := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff,head_value,isUnit_iff_ne_zero,
    map_ne_zero_iff _ inject_ι]
  rfl

theorem φ_strict (n : ℕ) (f : S K) :
    φ c f ∈ (m K)^n ↔ f ∈ (p c)^n := by
  rw [←chart_strict,value,m,jet_iff,jet_iff]
  simp only [MvPowerSeries.coeff_map,map_eq_zero_iff _ inject_ι]

theorem φ_axis (a : Base K) : φ c (axis a) = C (ι K a) := by
  rw [value,chart_axis,MvPowerSeries.map_C]

theorem φ_x : φ c 𝕏 = X Axis.x := by rw [value,chart_x,MvPowerSeries.map_X]
theorem φ_y : φ c (relY c) = X Axis.u := by rw [value,chart_y,MvPowerSeries.map_X]
theorem φ_z : φ c (relZ c) = X Axis.z := by rw [value,chart_z,MvPowerSeries.map_X]

#print axioms chart_ideal
#print axioms φ_strict
#print axioms unit_iff

end HigherReconstruction.D5Contact.Formal.Geometry.GenericChart

