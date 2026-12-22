import HigherReconstruction.DiagonalBRTVActualLiteralPeriodicStableEnd31
import HigherReconstruction.DiagonalBRTVActualFoldedCokerRepResidue31

/-! Apply the exact support-order statement to the actual original
literal Coker family and original graded H* Cat. The only order
input t is already specialized to these labels, this Coker family,
and the chosen original Dist. We do not infer t from H⁰ or construct
the geometric comparison here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (a : Affine F)
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 165000
private abbrev literalPeriodicCutTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => literalPeriodicCutTable31 k F

include h in
theorem actualLiteralPeriodicSupportCut31
    [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
    (dist : actualTableRawSumDistType31 (actualTableHOnly31 (ℒ)))
    (t : (s.actualLiteralEntryCokerRep31).Takahashi (actualTableRawSumCat31 (actualTableHOnly31 (ℒ)) dist))
    (hEq : (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence) (hF : F ≠ 0)
    (Q : Z2.Label F) :
    letI := actualTableRawSumCatEnriched31 (actualTableHOnly31 (ℒ)) dist
    (actualTableRawSumCat31 (actualTableHOnly31 (ℒ)) dist).FiniteEnd k Q ↔
      (actualTableRawSumCat31 (actualTableHOnly31 (ℒ)) dist).thickOf (ULift.up (Z2.fold (point hb))) Q :=
  letI := actualTableRawSumCatEnriched31 (actualTableHOnly31 (ℒ)) dist
  HigherReconstruction.Periodic.Cat.Rep.cut (actualFoldedCokerRepResidue31 k s a h hb hEq hF) t
    (actualLiteralPeriodicSupportStableEnd31 k s a dist) Q

#print axioms actualLiteralPeriodicSupportCut31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
