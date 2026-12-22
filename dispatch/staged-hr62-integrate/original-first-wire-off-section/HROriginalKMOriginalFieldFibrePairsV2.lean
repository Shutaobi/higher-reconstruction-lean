import HROriginalKMOriginalFieldFibreMap
import HROriginalKMSixArcPairPrincipal
import HROriginalKMPrincipalPushoutLocalizationInverse

/-! The original ordered pair localization commutes with the genuine
field fibre scalar. The two actual old legs induce the fibre maps;
no pair ring is recreated by discarding nilpotents. -/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalFieldFibrePairs
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixChartActualPrincipalRings HROriginalKMSixArcPairPrincipal
open HROriginalKMOriginalWireArcEquation HROriginalKMPrincipalPushoutLocalization
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {F : Type u} [Field F] (ρ : Local.BaseRing c →+* F) (a b : Option (Fin 5))

abbrev originalSixFieldWhole :=
  originalChartFieldFibreRing c (originalSixSurfaceWhole K a) i hi ρ
abbrev originalSixFieldPair :=
  originalChartFieldFibreRing c (originalSixSurfacePair K a b) i hi ρ

def originalSixFieldPairFst : originalSixFieldWhole K c i hi ρ a →+* originalSixFieldPair K c i hi ρ a b :=
  originalChartFieldFibreMap c (originalSixSurfaceWhole K a) (originalSixSurfacePair K a b)
    (originalSixPairFstRing K a b).hom rfl i hi ρ

def originalSixFieldPairSnd : originalSixFieldWhole K c i hi ρ b →+* originalSixFieldPair K c i hi ρ a b :=
  originalChartFieldFibreMap c (originalSixSurfaceWhole K b) (originalSixSurfacePair K a b)
    (originalSixPairSndRing K a b).hom (originalSixSurfacePair_snd K a b) i hi ρ

def originalSixFieldPairFstDen : originalSixFieldWhole K c i hi ρ a :=
  originalChartFieldFibre_oldWireRead c (originalSixSurfaceWhole K a) i hi ρ (originalSixPairFstDen K a b)

private def originalSixFieldPairData :
    Data (HROriginalWireBase.Surface K) F (originalSixChartRing K a) (originalSixPairRing K a b)
      (originalSixFieldWhole K c i hi ρ a) (originalSixFieldPair K c i hi ρ a b)
      (Localization.Away (originalSixPairFstDen K a b))
      (Localization.Away (originalSixFieldPairFstDen K c i hi ρ a b)) where
  d := originalSixPairFstDen K a b
  r := (ρ.comp (morphism c)).comp (wireToAffineArc c i hi)
  rE := originalSixSurfaceWhole K a
  rF := originalSixSurfacePair K a b
  b := (originalSixPairFstRing K a b).hom
  tS := originalChartFieldFibre_scalar c (originalSixSurfaceWhole K a) i hi ρ
  tE := originalChartFieldFibre_oldWireRead c (originalSixSurfaceWhole K a) i hi ρ
  uS := originalChartFieldFibre_scalar c (originalSixSurfacePair K a b) i hi ρ
  uF := originalChartFieldFibre_oldWireRead c (originalSixSurfacePair K a b) i hi ρ
  m := originalSixFieldPairFst K c i hi ρ a b
  tPush := (originalChartFieldFibre_isPushout_overWire c (originalSixSurfaceWhole K a) i hi ρ).flip
  uPush := (originalChartFieldFibre_isPushout_overWire c (originalSixSurfacePair K a b) i hi ρ).flip
  bOver := rfl
  mS := RingHom.ext (originalChartFieldFibreMap_scalar c (originalSixSurfaceWhole K a)
      (originalSixSurfacePair K a b) (originalSixPairFstRing K a b).hom rfl i hi ρ)
  mE := RingHom.ext (originalChartFieldFibreMap_old c (originalSixSurfaceWhole K a)
      (originalSixSurfacePair K a b) (originalSixPairFstRing K a b).hom rfl i hi ρ)
  e := originalSixPairFstPrincipalEquiv K a b
  read := RingHom.ext (originalSixPairFstPrincipalEquiv_reads K a b)
  oldLoc := inferInstance
  newLoc := (inferInstance : IsLocalization.Away (originalSixFieldPairFstDen K c i hi ρ a b)
    (Localization.Away (originalSixFieldPairFstDen K c i hi ρ a b)))

def originalSixFieldPairFstEquiv :
    Localization.Away (originalSixFieldPairFstDen K c i hi ρ a b) ≃+*
      originalSixFieldPair K c i hi ρ a b :=
  (originalSixFieldPairData K c i hi ρ a b).principalEquiv

theorem originalSixFieldPairFstEquiv_read (x : originalSixFieldWhole K c i hi ρ a) :
    originalSixFieldPairFstEquiv K c i hi ρ a b (algebraMap _ _ x) =
      originalSixFieldPairFst K c i hi ρ a b x :=
  (originalSixFieldPairData K c i hi ρ a b).principalEquiv_reads x

#print axioms originalSixFieldPairFst
#print axioms originalSixFieldPairSnd
#print axioms originalSixFieldPairFstEquiv
#print axioms originalSixFieldPairFstEquiv_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalFieldFibrePairs
