import HigherReconstruction.DiagonalBRTVActualSYCokerDGRouteNormalization31
import HigherReconstruction.DiagonalBRTVActualSYReferenceFoldedPV31
import HigherReconstruction.DiagonalBRTVActualFixedLiteralPresentationFromPoint31

/-! Convert an actual, canonically normalized BRTV dg route to the
marked fixed-literal presentation. The other route is the specified
original enhancement's identification with the actual SY model; its
actual residue mark is retained. Both dg routes remain necessary. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4300

theorem actualSYCokerDGRoute_carriesPrintedPoint31
    (τ : actualSYCokerDGRoute31 k F R) (η : actualSYCokerDGRouteNormalization31 k s a τ)
    (hn : F ≠ 0) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    {b : I → P k I} (hb : DiagonalMixed.Splits F b) :
    τ.carries (actualFixedLiteralPrintedPoint31 k hb)
      ((actualSYReferenceSingularity31 k (R:=R)).coh.atModule (Coh.residue R)) := by
  have hc := actualSYCokerDGRoute_carriesEntry31 k s a τ η (Z2.fold (PointRecovery.point hb))
  obtain ⟨hp⟩ := Table.Invertible.matching (actualSYReferenceFoldedPV_invertible31 k s h hb hn)
  exact τ.replete (Table.Match.refl _ _) hp hc

variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}

def actualFixedLiteralPresentationViaCokerDG31
    (hCokerEquiv : (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence)
    (τ : actualSYCokerDGRoute31 k F R) (η : actualSYCokerDGRouteNormalization31 k s a τ)
    (orig : Presentation (actualSYReferenceSingularity31 k (R:=R)) Z K)
    (hn : F ≠ 0) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    {b : I → P k I} (hb : DiagonalMixed.Splits F b) :
    Presentation (actualLiteralCanonicalSingularity31 k s a hCokerEquiv) Z K :=
  actualFixedLiteralPresentationFromPoint31 k s a hCokerEquiv hn h hb
    (orig.identify.trans τ.symm)
    ⟨_,orig.residue,actualSYCokerDGRoute_carriesPrintedPoint31 k s a τ η hn h hb⟩

#print axioms actualSYCokerDGRoute_carriesPrintedPoint31
#print axioms actualFixedLiteralPresentationViaCokerDG31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
