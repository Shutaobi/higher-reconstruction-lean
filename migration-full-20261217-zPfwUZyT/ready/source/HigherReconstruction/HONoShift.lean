import HigherReconstruction.HOEntry
import HigherReconstruction.HOAxis
import HigherReconstruction.D5GeoMFOddShift

/-!
# A concrete central factorization with no odd inverse modulo homotopy
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Spin
open Chart FormalCoordinateErasure
open MvPowerSeries (X C constantCoeff)
universe u
variable {K : Type u} [Field K]
local notation "χ" => (X Axis.x : Ring3 K)
local notation "υ" => (X Axis.u : Ring3 K)
local notation "ζ" => (X Axis.z : Ring3 K)
set_option maxHeartbeats 1800000



variable [CharZero K] (r : K) (hr : r*r = -1)

theorem erased_column (a : (test r hr).ZU K) :
    constantCoeff (a.val.1 (basis K 1) 0) = 0 ∧
    constantCoeff (a.val.1 (basis K 1) 1) = 0 := by
  have h := congrFun (LinearMap.congr_fun (congrArg Prod.fst ((test r hr).d_z a))
    (basis K 1)) 1
  rw [single_entry] at h
  exact missing (c:=a.val.2 (basis K 0) 1) (d:=a.val.2 (basis K 1) 1) h hr

theorem no_shift : ¬ Nonempty ((test r hr).Shift K) := by
  rintro ⟨j⟩
  obtain ⟨t,ht⟩ := j.ba
  have e := boundary_head r hr t
  rw [ht] at e
  change constantCoeff (j.b.val.2 (j.a.val.1 (basis K 1)) 1 - 1) = 0 at e
  obtain ⟨x,y⟩ := erased_column r hr j.a
  rw [last j.b.val.2,map_sub,map_add,map_mul,map_mul,x,y,zero_mul,zero_mul,
    add_zero,map_one,zero_sub] at e
  exact neg_ne_zero.mpr one_ne_zero e

#print axioms erased_column
#print axioms no_shift

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Spin

