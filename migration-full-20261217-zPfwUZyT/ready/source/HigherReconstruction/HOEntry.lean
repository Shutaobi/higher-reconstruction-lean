import HigherReconstruction.HOBlock
import HigherReconstruction.D5GeoMFLeibniz

/-!
# Read odd cochain equations on the second free generator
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



abbrev Vec (K : Type u) [Field K] := Fin 2 → Ring3 K

abbrev basis (K : Type u) [Field K] (i : Fin 2) : Vec K := Disk.unit (Ring3 K) i

theorem last (q : Module.End (Ring3 K) (Vec K)) (v : Vec K) :
    q v 1 = v 0 * q (basis K 0) 1 + v 1 * q (basis K 1) 1 := by
  rw [Disk.recover q v,Fin.sum_univ_succ,Fin.sum_univ_one]
  rfl

variable (r : K) (hr : r*r = -1)

theorem d_lower (v : Vec K) :
    (test r hr).d₁ v 1 = ζ*v 0 + neg r*v 1 := rfl

theorem d_upper :
    (test r hr).d₀ (basis K 1) 0 = υ * ζ := by
  change neg r * 0 + -(-(υ*ζ))*1 = _
  rw [mul_zero,zero_add,neg_neg,mul_one]

theorem d_right :
    (test r hr).d₀ (basis K 1) 1 = pos r := by
  change (-ζ)*0+pos r*1=_
  rw [mul_zero,zero_add,mul_one]

theorem single_entry (z : MF.U (Ring3 K) 2 2) :
    ((test r hr).d z).1 (basis K 1) 1 =
      ζ * z.1 (basis K 1) 0 + neg r * z.1 (basis K 1) 1 +
        (υ * ζ * z.2 (basis K 0) 1 + pos r * z.2 (basis K 1) 1) := by
  change (test r hr).d₁ (z.1 (basis K 1)) 1 + z.2 ((test r hr).d₀ (basis K 1)) 1 = _
  rw [d_lower,last z.2,d_upper,d_right]

theorem boundary_head (z : MF.U (Ring3 K) 2 2) :
    constantCoeff (((test r hr).d z).1 (basis K 1) 1) = 0 := by
  rw [single_entry]
  simp [pos,neg]

#print axioms single_entry
#print axioms boundary_head

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Spin

