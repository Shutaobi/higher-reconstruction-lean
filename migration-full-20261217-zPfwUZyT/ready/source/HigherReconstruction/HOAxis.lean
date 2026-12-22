import HigherReconstruction.GQChart
import HigherReconstruction.FormalCoordinateErasure

/-!
# The three axis restrictions detect a missing second column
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



@[simp] theorem co_erase (T : Finset Axis) (v : Ring3 K) :
    constantCoeff (erase T v) = constantCoeff v := by
  rw [←MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ←MvPowerSeries.coeff_zero_eq_constantCoeff_apply,erase,MvPowerSeries.coeff_rescale]
  simp

variable {r : K} {a b c d : Ring3 K}

/-- Restrict one scalar equation to each coordinate axis. In particular
the restriction to the u-axis detects a quadratic term invisible on
the tangent space. -/
def Column (r : K) (a b c d : Ring3 K) : Prop :=
  ζ*a + (χ-C r*υ^2)*b + (υ*ζ*c + (χ+C r*υ^2)*d) = 0

theorem z_axis (h : Column r a b c d) : constantCoeff a = 0 := by
  let T : Finset Axis := {Axis.x,Axis.u}
  have e : ζ * erase T a = 0 := by
    simpa [T] using congrArg (erase T) h
  simpa using congrArg constantCoeff (coordinate_regular _ _ e)

theorem x_axis (h : Column r a b c d) : constantCoeff b + constantCoeff d = 0 := by
  let T : Finset Axis := {Axis.z,Axis.u}
  have e : χ * (erase T b + erase T d) = 0 := by
    simpa [T,mul_add] using congrArg (erase T) h
  simpa using congrArg constantCoeff (coordinate_regular _ _ e)

theorem u_axis (h : Column r a b c d) (hr : r ≠ 0) :
    constantCoeff b = constantCoeff d := by
  let T : Finset Axis := {Axis.x,Axis.z}
  have e : -(C r * υ^2)*erase T b + C r * υ^2*erase T d = 0 := by
    simpa [T] using congrArg (erase T) h
  have l : υ * (υ * (C r * (erase T d - erase T b))) = 0 := by
    calc
      _ = -(C r * υ^2)*erase T b + C r * υ^2*erase T d := by ring
      _ = _ := e
  have k := coordinate_regular _ _ (coordinate_regular _ _ l)
  have g : r * (constantCoeff d - constantCoeff b) = 0 := by
    simpa using congrArg constantCoeff k
  exact (sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_left hr)).symm

theorem missing [CharZero K] (h : Column r a b c d) (hr : r*r = -1) :
    constantCoeff a = 0 ∧ constantCoeff b = 0 := by
  have hn : r ≠ 0 := by intro e;rw [e,zero_mul] at hr;exact neg_ne_zero.mpr one_ne_zero hr.symm
  have p := x_axis h
  rw [←u_axis h hn,←two_mul] at p
  exact ⟨z_axis h,(mul_eq_zero.mp p).resolve_left two_ne_zero⟩

#print axioms z_axis
#print axioms x_axis
#print axioms u_axis
#print axioms missing

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Spin

