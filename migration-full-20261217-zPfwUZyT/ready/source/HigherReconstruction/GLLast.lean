import HigherReconstruction.D5GeoRegularPair
import HigherReconstruction.FEMove

/-!
# The time coordinate is regular after cutting by the two section displacements
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Local
open IsLocalRing Singular V Section Height
open FiniteQuotient.Recognition.Periodic.Depth
open MvPowerSeries (X)
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)
local notation "𝕋" => (X t : S K)
local notation "𝕏" => (X x : S K)



local instance : IsDomain (S K) := NoZeroDivisors.to_isDomain _

omit [CharZero K] in
theorem plane_remainder (f : S K) : f - undo c (onYZ c f) ∈ yzPlane c := by
  obtain ⟨g,hg⟩ := divide y (center c f)
  obtain ⟨r,hr⟩ := divide z (onY c f)
  have ey : f - undo c (onY c f) = relY c * undo c g := by
    have e := congrArg (undo c) hg
    rw [center,map_sub,undo_forward,map_mul,undo_X,backward_y] at e
    exact e
  have ez : undo c (onY c f) - undo c (onYZ c f) = relZ c * undo c r := by
    have e := congrArg (undo c) hr
    rw [map_sub,map_mul,undo_X,backward_z] at e
    exact e
  rw [yzPlane,add_one_mem]
  refine ⟨undo c r,Ideal.mem_span_singleton.mpr ⟨undo c g,?_⟩⟩
  rw [←ez,←ey]
  abel

omit [CharZero K] in
theorem plane_at_time (f : S K) :
    f ∈ addOne (yzPlane c) 𝕋 ↔ drop t (onYZ c f) = 0 := by
  rw [add_one_mem]
  constructor
  · rintro ⟨g,hg⟩
    rw [ker_yz,RingHom.mem_ker,map_sub,map_mul,
      show onYZ c 𝕋 = 𝕋 by simpa only [axis_X] using on_axis_both c PowerSeries.X,
      sub_eq_zero] at hg
    rw [hg,map_mul,drop_X,if_pos rfl,zero_mul]
  · intro hf
    obtain ⟨g,hg⟩ := divide t (onYZ c f)
    rw [hf,sub_zero] at hg
    have he := plane_remainder c f
    rw [hg,map_mul,show undo c 𝕋 = 𝕋 by simpa only [axis_X] using undo_axis c PowerSeries.X] at he
    exact ⟨_,he⟩

theorem regular_time : NZ (twoEquations c) 𝕋 := by
  have nz : NZ (yzPlane c) 𝕋 := by
    apply NZ.prime (yz_prime c)
    rw [ker_yz,RingHom.mem_ker,
      show onYZ c 𝕋 = 𝕋 by simpa only [axis_X] using on_axis_both c PowerSeries.X]
    exact nonzero t
  have cut : NZ (addOne (yzPlane c) 𝕋) (H_c c) := by
    intro f h
    rw [plane_at_time,map_mul,square_on_plane,map_mul,map_pow,drop_X,
      if_neg (by decide : x ≠ t)] at h
    exact (plane_at_time c f).mpr ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (nonzero _)))
  have e := interchange nz cut
  have eq : twoEquations c = addOne (yzPlane c) (H_c c) := by
    simp only [twoEquations,equation,addOne,yzPlane,yLine]
    rw [sup_assoc,sup_comm (Ideal.span {H_c c})]
  rw [eq]
  exact e

#print axioms plane_at_time
#print axioms regular_time

end HigherReconstruction.D5Contact.Formal.Geometry.Local

