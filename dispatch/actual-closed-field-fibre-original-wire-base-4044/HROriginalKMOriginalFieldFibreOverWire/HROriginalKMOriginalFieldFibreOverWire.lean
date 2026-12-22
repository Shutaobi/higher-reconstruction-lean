import D5ActualOriginalChartFibreRing
import HROriginalKMOriginalCompletedChartPushoutOverWire

/-! Compute the literal field fibre over the original wire ring by
pasting its two certified scalar squares. This exposes the actual old
chart arrow for both whole charts and actual overlap charts. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalChartFieldFibre
open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalWireArcEquation
open HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K E F : Type u} [Field K] [CharZero K] [CommRing E] [Field F]
variable (c : K) (q : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E)
variable (i : K) (hi : i ^ 2 = -1) (ρ : Local.BaseRing c →+* F)

def originalChartFieldFibre_oldWireRead : E →+* originalChartFieldFibreRing c q i hi ρ :=
  (originalChartFieldFibre_arc c q i hi ρ).comp (chartToFirstArcTensor c q)

theorem originalChartFieldFibre_isPushout_overWire :
    IsPushout (CommRingCat.ofHom q) (CommRingCat.ofHom ((ρ.comp (morphism c)).comp (wireToAffineArc c i hi)))
      (CommRingCat.ofHom (originalChartFieldFibre_oldWireRead c q i hi ρ))
      (CommRingCat.ofHom (originalChartFieldFibre_scalar c q i hi ρ)) := by
  have h := ((originalChart_arc_overWire_isPushout c q i hi).flip.paste_horiz
    (originalChartFieldFibre_isPushout c q i hi ρ)).flip
  simpa only [originalChartFieldFibre_oldWireRead, ← CommRingCat.ofHom_comp] using h

#print axioms originalChartFieldFibre_isPushout_overWire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalChartFieldFibre
