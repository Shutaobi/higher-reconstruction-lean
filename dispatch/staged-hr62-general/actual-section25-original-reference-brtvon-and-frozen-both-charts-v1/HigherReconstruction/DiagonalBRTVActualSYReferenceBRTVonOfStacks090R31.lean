import HigherReconstruction.DiagonalBRTVLiteralFibreConstructedProjectiveQuartetOfStacks090R31
import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralFullSource21
import HigherReconstruction.DiagonalBRTVNonzeroNormalizedEquationCardPred31

/-! Supply the original BRTVon entrance on the fixed actual S_ref.
For each raw equation, use its own nonzero and order-two hypotheses
and its own Fibre.ofEquiv. The regular-list extension is a named
input at each finite set of actual ambient coordinates. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open FormalDiagonalHessian BRTV BRTV.BoundedCoh BRTV.SYStalk.OmegaCup31 PointRecovery.Morita
variable {k R : Type} [Field k] [CommRing R] [_root_.Algebra k R] [IsLocalRing R]

theorem actualSYReferenceBRTVon_of_namedLiteralStacks090R31
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hLift : NativeBoundedProjectiveLiftStacks0649_31 R)
    (hCW : CW93PublishedFiniteStatement31 k R)
    (hStacks : ∀ (ι : Type) [Fintype ι], Fibre.NativeDepthSingletonExtendStacks090R31 (P k ι)) :
    BRTVon (actualSYReferenceSingularity31 k (R:=R)) := by
  refine actualSYReferenceBRTVon_of_literalFibrePackets21 ?_
  intro I finI decI q nz hd e
  let d := Fintype.card I - 1
  have hcard : Fintype.card I = d + 1 := BRTV.nonzeroEquationCardPred31 hd nz
  exact ⟨Fibre.constructedProjectiveQuartetInputsOfStacks090R31 (Fibre.ofEquiv e)
    (BRTV.affine nz) d hcard hNamed hLift hCW (hStacks I)⟩

#print axioms actualSYReferenceBRTVon_of_namedLiteralStacks090R31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
