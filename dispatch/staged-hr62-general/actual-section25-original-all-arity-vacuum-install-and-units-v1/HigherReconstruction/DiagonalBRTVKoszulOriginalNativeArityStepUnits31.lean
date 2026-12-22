import HigherReconstruction.DiagonalBRTVKoszulOriginalNativeArityStepInstall31

/-! Strict units persist under the actual one-length Koszul correction.
Only already normalized input rows are used in the vacuum branch. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice

open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap

open scoped Classical

variable {k I : Type} [Field k] [Fintype I] {b : I → P k I}
local notation "Z" => (HExt.model b false)
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))
local notation "g" => (susp (J I))
local notation "vac" => (Sigma.mk (0 : ℤ) (vacuumColumn I) : Sigma (J I))

private theorem originalKoszulNativeInstalledVacuumRowsZero31
    (A : Retraction b) (m : Ops k (Sigma (J I)))
    (F : Words k (Sigma (J I)) →ₗ[k] (X).T)
    (hm : BarNormalizedDefect.UnitOps g vac m) (hF : DGSide.Lift.Unital vac F)
    (w : List (Sigma (J I))) (hv : vac ∈ w) (hw : 2 ≤ w.length) :
    originalKoszulNativeStepOpsRow31 A m F w = 0 ∧
      originalKoszulNativeStepMapRow31 A m F w = 0 := by
  let n := degree g w + 1
  let o : (Z).c.X (n + 1) := originalKoszulNativeStepCoord31 (b := b) m F w
  have hRows : o = 0 ∧ -(A.t n o) = 0 ∧
      koszulCoordinateLetters31 (n + 1) (A.p (n + 1) o) = 0 :=
    originalKoszulNative_vacuumStepRowsZero31 A m F hm hF w hv hw
  refine ⟨hRows.2.2, ?_⟩
  change Assemble.put Z n (-(A.t n o)) = 0
  rw [hRows.2.1, map_zero]

theorem originalKoszulNativeInstallUnitsAt31
    (A : Retraction b) (m : Ops k (Sigma (J I)))
    (F : Words k (Sigma (J I)) →ₗ[k] (X).T)
    (hm : BarNormalizedDefect.UnitOps g vac m) (hF : DGSide.Lift.Unital vac F)
    (N : ℕ) (hN : 3 ≤ N) :
    BarNormalizedDefect.UnitOps g vac (originalKoszulNativeInstallOpsAt31 A m F N) ∧
      DGSide.Lift.Unital vac (originalKoszulNativeInstallMapAt31 A m F N) := by
  refine ⟨?_, ?_⟩
  · refine ⟨hm.degree_unit, ?_, ?_, ?_, ?_⟩
    · intro a
      have hOff : ([a] : List (Sigma (J I))).length ≠ N := by
        change (1 : ℕ) ≠ N
        omega
      rw [originalKoszulNativeInstallOpsAt_read31, if_neg hOff, add_zero]
      exact hm.unary_zero a
    · intro a
      have hOff : ([vac, a] : List (Sigma (J I))).length ≠ N := by
        change (2 : ℕ) ≠ N
        omega
      rw [originalKoszulNativeInstallOpsAt_read31, if_neg hOff, add_zero]
      exact hm.unit_left a
    · intro a
      have hOff : ([a, vac] : List (Sigma (J I))).length ≠ N := by
        change (2 : ℕ) ≠ N
        omega
      rw [originalKoszulNativeInstallOpsAt_read31, if_neg hOff, add_zero]
      exact hm.unit_right a
    · intro w hv hw
      by_cases hit : w.length = N
      · have hz := (originalKoszulNativeInstalledVacuumRowsZero31 A m F hm hF
          w hv (by omega)).1
        rw [originalKoszulNativeInstallOpsAt_read31, if_pos hit, hz, add_zero]
        exact hm.higher_zero w hv hw
      · rw [originalKoszulNativeInstallOpsAt_read31, if_neg hit, add_zero]
        exact hm.higher_zero w hv hw
  · refine ⟨?_, ?_, ?_⟩
    · have hOff : ([] : List (Sigma (J I))).length ≠ N := by
        change (0 : ℕ) ≠ N
        omega
      rw [originalKoszulNativeInstallMapAt_read31, if_neg hOff, add_zero]
      exact hF.nil
    · have hOff : ([vac] : List (Sigma (J I))).length ≠ N := by
        change (1 : ℕ) ≠ N
        omega
      rw [originalKoszulNativeInstallMapAt_read31, if_neg hOff, add_zero]
      exact hF.unit
    · intro w hv hw
      by_cases hit : w.length = N
      · have hz := (originalKoszulNativeInstalledVacuumRowsZero31 A m F hm hF w hv hw).2
        rw [originalKoszulNativeInstallMapAt_read31, if_pos hit, hz, add_zero]
        exact hF.higher w hv hw
      · rw [originalKoszulNativeInstallMapAt_read31, if_neg hit, add_zero]
        exact hF.higher w hv hw

#print axioms originalKoszulNativeInstallUnitsAt31

end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
