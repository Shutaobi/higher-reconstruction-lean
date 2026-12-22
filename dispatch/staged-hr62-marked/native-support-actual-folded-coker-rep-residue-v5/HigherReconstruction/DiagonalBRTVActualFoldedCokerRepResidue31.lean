import HigherReconstruction.DiagonalBRTVAbstractRepResidueFactory31
import HigherReconstruction.DiagonalBRTVActualFoldedCokerRepResidueFacts31
import HigherReconstruction.DiagonalBRTVLiteralEntryCokerRep31

/-! The actual literal Coker Rep has the exact original folded point
as a residue object. Specialize the fixed-family factory to the
very same representative family and literal label; leave the
dependent result type inferred by this single exact application. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian DiagonalMixed
open PointRecovery PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (a : Affine F)
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 155000

include a h in
omit [IsLocalRing R] in
theorem actualFoldedCokerRepResidue_onRepNonzero31 :
    ((s.actualLiteralEntryCokerRep31).freeCover (ULift.up (Z2.fold (point hb)))).identity ≠ 0 := by
  rw [s.actualLiteralEntryCokerRep_cover31 (ULift.up (Z2.fold (point hb)))]
  exact actualFoldedCokerRepResidue_identity_ne_zero31 k s a h hb

include h in
def actualFoldedCokerRepResidue31
    (hEq : (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence) (hF : F ≠ 0) :=
  repResidueOfStableIdentity31 (s.actualLiteralEntryCokerRep31) (ULift.up (Z2.fold (point hb)))
    (actualFoldedCokerRepResidue_scalarIdentity31 k s a h hb hEq hF)
    (actualFoldedCokerRepResidue_onRepNonzero31 k s a h hb)

#print axioms actualFoldedCokerRepResidue_onRepNonzero31
#print axioms actualFoldedCokerRepResidue31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
