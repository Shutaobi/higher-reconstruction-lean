import HigherReconstruction.PeifferNodeMaximal
import HigherReconstruction.DiagonalPeriodAmbient

/-! # The node as an actual chart for the point recovery calculation -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open Characteristic.K Characteristic.K.Axis Characteristic.K.Axis.MatrixBar.FirstJet
open PointRecovery.Morita
universe u
variable (k : Type u) [Field k] [CharZero k]
set_option maxHeartbeats 800000

def point : MatrixBar.FirstJet.Chart (omitted k) (column k) where
  F := quad k
  hb := splitting k
  h := quadratic
  ad := adapted k
  hm := maximal

omit [CharZero k] in
theorem normal : PointRecovery.Corner.Normal (some (sq k)) (yrow k) (zrow k) (column k) where
  square i e := by
    rw [Option.some.inj e]
    refine ⟨by simp [sq,zrow,z],1,one_ne_zero,?_⟩
    rw [one_smul]
    rfl
  high j a b c := by
    have h : j ∉ removed k := by
      rw [removed,Characteristic.K.Axis.Residual.mem_axes]
      rintro (⟨i,rfl⟩|⟨i,rfl⟩|h)
      · exact a ⟨i,rfl⟩
      · exact b ⟨i,rfl⟩
      · exact c h
    rw [(outside k _).mp h]
    exact Submodule.zero_mem _

abbrev rest := Characteristic.K.Axis.Residual.Small.Rest (removed k)
abbrev zeroColumn : rest k → MvPowerSeries (rest k) k := 0

variable {α : k} (h : α*α = -1)
include h in
theorem from_zero :
    Zigzag (Characteristic.K.Axis.Residual.Square.algebra (zeroColumn k))
      ((blocks k).ordinaryP (point k).ad (fun _ => false)).algebra := by
  have t := Zigzag.right _ (corner_quasi k h)
  rw [residual_zero] at t
  exact t

#print axioms point
#print axioms normal
#print axioms from_zero
end HigherReconstruction.ResidueDual.Node.Chart

