import HigherReconstruction.DiagonalBRTVLiteralClosedRetractCoefficientArrows21
import HigherReconstruction.DiagonalBRTVLiteralClosedMatrixRead21

/-! One exact original cone arrow over a fixed coefficient field.
The selected endpoint factors are unchanged. Entrywise readback
implies both the homogeneous slot and its actual closed equation. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u v
variable {k : Type u} [Field k] {I : Type v}
  {F : MvPowerSeries I k} {L : Subfield k}
  {f : LiteralTreeLiftedPotential21 F L} {Q T : Label F}
  (dQ : LiteralTreeCoefficientFactor21 Q.down L f)
  (dT : LiteralTreeCoefficientFactor21 T.down L f)

private abbrev coneCoeffArrowTable21 (k : Type u) [Field k]
    (F : MvPowerSeries I k) := (literal (algebraMap k (MvPowerSeries I k)) F).dg

theorem literalClosedConeCoefficientArrow21
    (c : (coneCoeffArrowTable21 k F).ZMap Q T 0)
    (x : Matrix T.down.size.idx Q.down.size.idx (MvPowerSeries I L))
    (hx : x.map (MvPowerSeries.map L.subtype) =
      literalClosedMatrix21 (algebraMap k (MvPowerSeries I k)) c) :
    ∃ c₀ : (coneCoeffArrowTable21 L f.val).ZMap
        (literalTreeChosenFactorLabel21 dQ) (literalTreeChosenFactorLabel21 dT) 0,
      (literalClosedMatrix21 (algebraMap L (MvPowerSeries I L)) c₀).map
        (MvPowerSeries.map L.subtype) =
      literalClosedMatrix21 (algebraMap k (MvPowerSeries I k)) c := by
  let ψ := algebraMap k (MvPowerSeries I k)
  let ψ₀ := algebraMap L (MvPowerSeries I L)
  let q₀ := literalTreeChosenFactorLabel21 dQ
  let t₀ := literalTreeChosenFactorLabel21 dT
  have hSlot : x ∈ q₀.down.size.entries t₀.down.size (MvPowerSeries I L) 0 :=
    LiteralTreeCoefficientFactor21.matrixGrade_of_read21 Q.down.size T.down.size 0
      hx (literalClosedMatrix_mem21 ψ c)
  let z : q₀.down.size.entries t₀.down.size (MvPowerSeries I L) 0 := ⟨x,hSlot⟩
  have hcomm : dT.D * x = x * dQ.D := by
    apply LiteralTreeCoefficientFactor21.matrixCoefficient_injective21 (L:=L)
    have hleft : (dT.D * x).map (MvPowerSeries.map L.subtype) =
        T.down.D * literalClosedMatrix21 ψ c :=
      LiteralTreeCoefficientFactor21.mapProduct_read21 dT.read hx
    have hright : (x * dQ.D).map (MvPowerSeries.map L.subtype) =
        literalClosedMatrix21 ψ c * Q.down.D :=
      LiteralTreeCoefficientFactor21.mapProduct_read21 hx dQ.read
    exact hleft.trans ((literalClosedMatrix_comm21 ψ c).trans hright.symm)
  have hdiff : t₀.down.D * z.val - twist 0 (z.val * q₀.down.D) = 0 := by
    have e : t₀.down.D * z.val = z.val * q₀.down.D := hcomm
    simpa [twist] using sub_eq_zero.mpr e
  let c₀ : (coneCoeffArrowTable21 L f.val).ZMap q₀ t₀ 0 := by
    refine ⟨literalMatrixFromSlot31 ψ₀ q₀ t₀ 0 z,?_⟩
    apply literalMatrixRaw_injective31 ψ₀ q₀ t₀ (0+1)
    have hraw := entry_d ψ₀ (literalMatrixFromSlot31 ψ₀ q₀ t₀ 0 z)
    rw [literalMatrixFromSlot_raw31] at hraw
    exact (hraw.trans hdiff).trans (literalMatrixRaw_zero31 ψ₀ q₀ t₀ (0+1)).symm
  refine ⟨c₀,?_⟩
  have hread : literalClosedMatrix21 ψ₀ c₀ = x :=
    (literalClosedMatrix_raw21 ψ₀ c₀).trans (literalMatrixFromSlot_raw31 ψ₀ q₀ t₀ 0 z)
  exact (congrArg (fun m : Matrix T.down.size.idx Q.down.size.idx (MvPowerSeries I L) =>
    m.map (MvPowerSeries.map L.subtype)) hread).trans hx

#print axioms literalClosedConeCoefficientArrow21
end HigherReconstruction.PointRecovery.Morita.Z2
end
