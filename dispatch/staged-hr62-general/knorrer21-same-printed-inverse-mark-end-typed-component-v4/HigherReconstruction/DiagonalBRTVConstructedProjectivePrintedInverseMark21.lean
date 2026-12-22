import HigherReconstruction.DiagonalBRTVInverseCokerMarkedComponent21
import HigherReconstruction.DiagonalBRTVConstructedProjectiveInverseCokerLaw21
import HigherReconstruction.DiagonalBRTVActualSYReferenceFoldedPVTable31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiteralPointFoldLiftMatch31

/-! The inverse dg route at the literal Fold point uses the original
folded PV arrow to the canonical residue. The actual ordinary inverse
law fixes the comparison with the printed label. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ConstructedProjectiveQuartetInputs31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita SYStalk.OmegaCup31
open MvPowerSeries DiagonalOrdinary DiagonalMixed DiagonalRight PointRecovery
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {s : Fibre k R F} {b : I → P k I}

abbrev printedInverseFoldPoint21 (hb : Splits F b) :
    Table.OriginalHZeroObj31 (ordinary F).model.dg := ⟨nativeAllKoszulPrintedPointLabel31 hb⟩

abbrev printedInverseCanonicalResidue21 (k R : Type u) [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] :=
  (actualSYReferenceCoherentTableProjection31 k R).obj ⟨Coh.residue R⟩

variable (a : Affine F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

abbrev printedInverseFoldPV21 (hF : F ≠ 0) :
    (actualSYReferenceLiteralCokerFunctor31 k s a).obj (printedInverseFoldPoint21 hb) ≅
      printedInverseCanonicalResidue21 k R :=
  actualSYReferenceFoldedPVTableIso31 k s h hb hF

abbrev printedInverseHZeroFunctor21 (p : ConstructedProjectiveQuartetInputs31 s) (a : Affine F) :
    Table.OriginalHZeroObj31 (actualSYReferenceSingularity31 k (R:=R)).model.dg ⥤
      Table.OriginalHZeroObj31 (ordinary F).model.dg :=
  (p.syRoute21 a).originalHZeroEquiv31.functor

variable (p : ConstructedProjectiveQuartetInputs31 s)
local notation "S₀" => actualSYReferenceLiteralCokerFunctor31 k s a
local notation "G₀" => printedInverseHZeroFunctor21 p a
local notation "λ₀" => p.inverseCokerLaw21 a

def printedInverseFoldResidueIso21 (hF : F ≠ 0) :
    (G₀).obj (printedInverseCanonicalResidue21 k R) ≅ printedInverseFoldPoint21 hb :=
  inverseCokerMarkedIso21 (S₀) (G₀) (λ₀) (printedInverseFoldPV21 (s:=s) a h hb hF)

/-- Keep the projection of the precise ordinary PV arrow at the two
typed canonical H⁰ labels, before applying the inverse functor. -/
def printedInverseFoldPVArrow21 :
    (S₀).obj (printedInverseFoldPoint21 hb) ⟶ printedInverseCanonicalResidue21 k R :=
  (actualSYReferenceCoherentTableProjection31 k R).map (show
    (⟨s.entryCok (Z2.fold (point hb))⟩ : OriginalCohCat31 R) ⟶ ⟨Coh.residue R⟩
      from s.foldedPVEntryArrow31 h hb)

theorem printedInverseFoldPV_homRead21 (hF : F ≠ 0) :
    (printedInverseFoldPV21 (s:=s) a h hb hF).hom =
      printedInverseFoldPVArrow21 (s:=s) a h hb :=
  actualSYReferenceFoldedPVTableIso_hom31 k s h hb hF

def printedInverseFoldPVMap21 :
    (G₀).obj ((S₀).obj (printedInverseFoldPoint21 hb)) ⟶
      (G₀).obj (printedInverseCanonicalResidue21 k R) :=
  (G₀).map (printedInverseFoldPVArrow21 (s:=s) a h hb)

def printedInverseFoldCokerComponent21 :
    (G₀).obj ((S₀).obj (printedInverseFoldPoint21 hb)) ⟶ printedInverseFoldPoint21 hb :=
  inverseCokerMarkedComponent21 (S₀) (G₀) (λ₀) (printedInverseFoldPoint21 hb)

theorem printedInverseFoldResidue_arrow21 (hF : F ≠ 0) :
    printedInverseFoldPVMap21 a h hb p ≫ (printedInverseFoldResidueIso21 a h hb p hF).hom =
      printedInverseFoldCokerComponent21 a hb p :=
  inverseCokerMarkedIso_arrow_component21 (S₀) (G₀) (λ₀)
    (printedInverseFoldPV21 (s:=s) a h hb hF)
    (printedInverseFoldPVArrow21 (s:=s) a h hb) (printedInverseFoldPV_homRead21 (s:=s) a h hb hF)

#print axioms printedInverseFoldPoint21
#print axioms printedInverseCanonicalResidue21
#print axioms printedInverseFoldPV21
#print axioms printedInverseHZeroFunctor21
#print axioms printedInverseFoldResidueIso21
#print axioms printedInverseFoldPVArrow21
#print axioms printedInverseFoldPV_homRead21
#print axioms printedInverseFoldPVMap21
#print axioms printedInverseFoldCokerComponent21
#print axioms printedInverseFoldResidue_arrow21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ConstructedProjectiveQuartetInputs31
end
