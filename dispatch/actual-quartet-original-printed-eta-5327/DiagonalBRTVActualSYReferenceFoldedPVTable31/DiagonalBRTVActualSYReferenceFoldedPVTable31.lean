import HigherReconstruction.DiagonalBRTVActualSYReferenceFoldedPV31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedProjection31

/-! Rewrap only the H⁰ labels of the original folded PV isomorphism.
Its ordinary arrow is the same coherent projected linear map, through
the checked identity-on-morphisms conversion used by literal Σ. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian MvPowerSeries DiagonalOrdinary DiagonalMixed DiagonalRight PointRecovery
open PointRecovery.Morita
open Source.Raw (originalTableHZeroAsTable31)
universe u
variable (k R : Type u) [Field k] [CommRing R] [Algebra k R]

abbrev actualSYReferenceCoherentTableProjection31 :=
  (OriginalCohCat31.projectionFunctor31 (actualSYReferenceSingularity31 k (R:=R))) ⋙
    originalTableHZeroAsTable31 (actualSYReferenceSingularity31 k (R:=R)).model

variable {R} {I : Type u} [Fintype I] [IsLocalRing R] {F : P k I}
variable {b : I → P k I} (s : Fibre k R F)
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

def actualSYReferenceFoldedPVTableIso31 (hF : F ≠ 0) :
    (actualSYReferenceCoherentTableProjection31 k R).obj ⟨s.entryCok (Z2.fold (point hb))⟩ ≅
      (actualSYReferenceCoherentTableProjection31 k R).obj ⟨Coh.residue R⟩ :=
  (originalTableHZeroAsTable31 (actualSYReferenceSingularity31 k (R:=R)).model).mapIso
    (actualSYReferenceFoldedPVIso31 k s h hb hF)

theorem actualSYReferenceFoldedPVTableIso_hom31 (hF : F ≠ 0) :
    (actualSYReferenceFoldedPVTableIso31 k s h hb hF).hom =
      (actualSYReferenceCoherentTableProjection31 k R).map (show
        (⟨s.entryCok (Z2.fold (point hb))⟩ : OriginalCohCat31 R) ⟶ ⟨Coh.residue R⟩
          from s.foldedPVEntryArrow31 h hb) :=
  congrArg (fun f => (originalTableHZeroAsTable31
    (actualSYReferenceSingularity31 k (R:=R)).model).map f)
    (actualSYReferenceFoldedPVIso_hom31 k s h hb hF)

#print axioms actualSYReferenceCoherentTableProjection31
#print axioms actualSYReferenceFoldedPVTableIso31
#print axioms actualSYReferenceFoldedPVTableIso_hom31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
