import HigherReconstruction.DiagonalBRTVActualSYCokerDGRoutePresentation31
import HigherReconstruction.DiagonalSelectedTwCycle

/-! Same original typed support, transported only along the actual
Coker dg route with its verified normalization. Every stable
endomorphism, Takahashi, residue and cone-sign input is reused on
exactly the original Periodic model. An H-zero equivalence alone
does not supply the dg route or the native support geometry. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)

variable (k : Type) [Field k] {I R : Type} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4300

def actualFixedLiteralSupportViaCokerDG31
    (hCokerEquiv : (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence)
    (τ : actualSYCokerDGRoute31 k F R) (η : actualSYCokerDGRouteNormalization31 k s a τ)
    (M : Split.SupportModel (actualSYReferenceSingularity31 k (R:=R)))
    (hn : F ≠ 0) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    {c : I → P k I} (hc : DiagonalMixed.Splits F c) :
    Split.SupportModel (actualLiteralCanonicalSingularity31 k s a hCokerEquiv) where
  O := M.O
  L := M.L
  enriched := M.enriched
  z := M.z
  x := M.x
  rep := M.rep
  at_point := by
    letI : Cat.Enriched k M.L := M.enriched
    exact actualFixedLiteralPresentationViaCokerDG31 k s a hCokerEquiv τ η M.at_point hn h hc
  sign := M.sign
  local_test := M.local_test

#print axioms actualFixedLiteralSupportViaCokerDG31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
