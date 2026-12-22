import HigherReconstruction.DiagonalBRTVLiteralClosedTreeCoefficientRead21
import HigherReconstruction.DiagonalBRTVLiteralClosedTreeCoefficientCover21
import HigherReconstruction.DiagonalBRTVLiteralTreeFactorFixedCoefficient21

/-! Given an already related child, attach just the original signed retract.
The fixed coefficient field and generator do not change. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} {I : Type v} [Field k]
  {F : MvPowerSeries I k} {L : Subfield k} {f : LiteralTreeLiftedPotential21 F L}
  {K X Y : Label F} (dK : LiteralTreeCoefficientFactor21 K.down L f)

local notation "ψ" => algebraMap k (MvPowerSeries I k)
local notation "φ" => algebraMap L (MvPowerSeries I L)
local notation "liftLabel" => literalTreeChosenFactorLabel21

theorem literalClosedTreeCoefficientRead_retract_of_support21
    (q : (literalCoeffRetractTable21 k F).FiniteClosedRetractNode21 X Y)
    {t : LiteralFiniteClosedMatrixTree21 ψ K Y}
    {dY : LiteralTreeCoefficientFactor21 Y.down L f}
    {t₀ : LiteralFiniteClosedMatrixTree21 φ (liftLabel dK) (liftLabel dY)}
    (child : LiteralClosedTreeCoefficientRead21 dK dY t t₀)
    (hd : LiteralTreeMatrixHasCoefficients21 L X.down.D)
    (hi : LiteralTreeMatrixHasCoefficients21 L
      (raw ψ (q:=X) (r:=Y) (n:=q.1) q.2.inc.val))
    (hp : LiteralTreeMatrixHasCoefficients21 L
      (raw ψ (q:=Y) (r:=X) (n:=(-q.1)) q.2.proj.val))
    (hh : LiteralTreeMatrixHasCoefficients21 L
      (raw ψ (q:=X) (r:=X) (n:=(-1)) q.2.homotopy)) :
    ∃ dX : LiteralTreeCoefficientFactor21 X.down L f,
      ∃ r₀ : (literalCoeffRetractTable21 L f.val).FiniteClosedGradedRetract21
        (liftLabel dX) (liftLabel dY) q.1,
        LiteralClosedTreeCoefficientRead21 dK dX
          (FiniteWitnessTree21.retract q t)
          (FiniteWitnessTree21.retract ⟨q.1,r₀⟩ t₀) := by
  obtain ⟨n,r⟩ := q
  obtain ⟨D,hD⟩ := hd
  obtain ⟨i,hi⟩ := hi
  obtain ⟨p,hp⟩ := hp
  obtain ⟨h,hh⟩ := hh
  let dX : LiteralTreeCoefficientFactor21 X.down L f :=
    LiteralTreeCoefficientFactor21.of_matrixRead21 (f:=f) D hD
  obtain ⟨r₀,hi₀,hp₀,hh₀⟩ :=
    literalClosedRetractCoefficient_of_fixedReads21 dX dY r i p h hi hp hh
  exact ⟨dX,r₀,
    LiteralClosedTreeCoefficientRead21.retract (dQ:=dX) (dT:=dY) r r₀ hi₀ hp₀ hh₀ child⟩

#print axioms literalClosedTreeCoefficientRead_retract_of_support21
end HigherReconstruction.PointRecovery.Morita.Z2
end
