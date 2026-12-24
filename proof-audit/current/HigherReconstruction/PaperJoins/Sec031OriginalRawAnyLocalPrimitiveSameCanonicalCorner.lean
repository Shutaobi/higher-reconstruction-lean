import HigherReconstruction.PaperJoins.Sec031OriginalRawSplitLiteralPrimitiveWithoutMaximalOmissions
import HigherReconstruction.HHBarCharHyperDecompose
import HigherReconstruction.DiagonalMoritaPrimitive

/-! Any actual local homotopy retract of the arbitrary raw Koszul tensor
factorization compares to the same canonical product primitive. The
finite family of shifted pieces is the already-proved actual decomposition
of this very Koszul factorization, not a chosen Cartesian chart. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open PointRecovery PointRecovery.Morita
open DiagonalPowerBoxes DiagonalMixed
universe u v w
variable {k : Type u} [Field k] [CharZero k]
  {I : Type v} [Fintype I] [DecidableEq I] {J : Type w} [Fintype J]
  (A : Split k I J)
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

/-- A primitive summand in the Krull–Schmidt interpretation of
the idempotent-complete homotopy category has its actual local H⁰.
No primitive of a different model is substituted. This lemma takes
the two actual homotopy-retract maps in Table.Split and precisely
that local condition. -/
theorem originalRawLocalPrimitiveEndComparison31
    (U : Probe (R k I) (curvature A.potential))
    (r : (PointRecovery.Morita.pair (algebraMap k (R k I)) U
      (PointRecovery.point A.originalRawColumnsSplit31)).Split false true)
    (hU : IsLocalRing (H0 (Endk (algebraMap k (R k I)) U))) :
    Zigzag (Endk (algebraMap k (R k I)) U) A.originalRawPrimitiveDGEnd31 := by
  let φ := algebraMap k (R k I)
  let V := A.originalRawColumnsBlocks31.primitive A.originalRawColumnsSplit31
  change Zigzag (Endk φ U) (Endk φ V)
  letI : IsLocalRing (H0 (Endk φ U)) := hU
  haveI : IsLocalRing (H0 (Characteristic.Upper.endDG U)) := Corner.via_local (KS.localIso φ U)
  haveI : IsLocalRing (H0 (Endk φ V)) :=
    PointRecovery.Morita.primitive_local A.originalRawColumnsBlocks31 A.originalRawColumnsSplit31
      A.originalRawColumnsAdapted31 A.originalRawColumnsNormal31 A.originalRawColumnsOrigin31
  haveI : IsLocalRing (H0 (Characteristic.Upper.endDG V)) := Corner.via_local (KS.localIso φ V)
  obtain ⟨a⟩ := PointRecovery.Morita.through φ r
  obtain ⟨_,_,⟨b⟩⟩ := KS.through_retract
    (A.originalRawColumnsBlocks31.generated A.originalRawColumnsSplit31)
  obtain ⟨s⟩ := (a.trans b).comparison φ
  exact Zigzag.viaComparison s

#print axioms originalRawLocalPrimitiveEndComparison31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
