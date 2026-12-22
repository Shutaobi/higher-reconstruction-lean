import HigherReconstruction.DiagonalBRTVActualFoldedCokerRepResidue31

/-! The exact original folded Coker representative has nonfree locus
equal to the closed point, by its actual residue structure. This is
the input to the later genuine Takahashi thick-generation theorem;
it does not substitute a model or assert that thick-order here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (a : Affine F)
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
set_option maxRecDepth 5250
set_option synthInstance.maxHeartbeats 160000

include h in
theorem actualFoldedCokerRep_nonfree_closedPoint31
    (hEq : (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence) (hF : F ≠ 0) :
    (s.actualLiteralEntryCokerRep31).nf (ULift.up (Z2.fold (point hb))) =
      {IsLocalRing.maximalIdeal R} :=
  HigherReconstruction.Periodic.Cat.Rep.Residue.nf_eq
    (actualFoldedCokerRepResidue31 k s a h hb hEq hF)

#print axioms actualFoldedCokerRep_nonfree_closedPoint31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
