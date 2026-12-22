import HROriginalKMSixChartSurfaceRingDiagram
import D5GeoKMUniversalSixthActualReciprocalEquiv

/-! Every ordered native intersection ring is the actual first
chart's localization at its own literal switching denominator.
The representative map is exactly the first leg already checked
as part of the six-chart native surface diagram. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixChartActualPrincipalRings

open CategoryTheory CategoryTheory.Limits
open W4Universal UniversalResidual OriginalRatioAmbient HROriginalKMSixChartSurfaceRingDiagram
open OriginalRatioAmbient.HROriginalSecondPivotBands
universe u
variable (K : Type u) [Field K] [CharZero K]

private def awayOneBack (A : Type u) [CommRing A] : Localization.Away (1 : A) →+* A :=
  IsLocalization.Away.lift (S := Localization.Away (1 : A)) (g := RingHom.id A) 1 (by exact isUnit_one)

private theorem awayOneBack_reads (A : Type u) [CommRing A] (a : A) :
    awayOneBack A (algebraMap A (Localization.Away (1 : A)) a) = a :=
  IsLocalization.Away.lift_eq (S := Localization.Away (1 : A)) (g := RingHom.id A)
    1 (by exact isUnit_one) a

private def awayOneEquiv (A : Type u) [CommRing A] : Localization.Away (1 : A) ≃+* A :=
  RingEquiv.ofRingHom (awayOneBack A) (algebraMap A (Localization.Away (1 : A)))
    (RingHom.ext (awayOneBack_reads A)) (by
      apply IsLocalization.ringHom_ext (Submonoid.powers (1 : A))
      apply RingHom.ext
      intro a
      change algebraMap A (Localization.Away (1 : A)) (awayOneBack A (algebraMap A (Localization.Away (1 : A)) a)) =
        algebraMap A (Localization.Away (1 : A)) a
      rw [awayOneBack_reads])

def originalSixPairFstDen : (a b : Option (Fin 5)) → originalSixChartRing K a
  | some i, some j => pivotSwitchDenominator K i (slotBand i j)
  | some i, none => sixthPivotDenominator K i
  | none, some _ => oldUBaseToPu K (oldUV K)
  | none, none => 1

private def pivotCommonLocalizationEquiv (i : Fin 5) :
    Localization.Away (sixthPivotDenominator K i) ≃ₐ[EAt K i] SixthPivotDoubleOpen K i := by
  letI := sixthPivotDouble_isLocalization K i
  exact IsLocalization.algEquiv (Submonoid.powers (sixthPivotDenominator K i))
    (Localization.Away (sixthPivotDenominator K i)) (SixthPivotDoubleOpen K i)

def originalSixPairFstPrincipalEquiv :
    (a b : Option (Fin 5)) → Localization.Away (originalSixPairFstDen K a b) ≃+* originalSixPairRing K a b
  | some i, some j => RingEquiv.refl _
  | some i, none => (pivotCommonLocalizationEquiv K i).toRingEquiv.trans (sixthPivotToOldCommonEquiv K i)
  | none, some _ => exactReciprocalSixthCommonEquiv K
  | none, none => awayOneEquiv (OldUPrincipal K)

theorem originalSixPairFstPrincipalEquiv_reads (a b : Option (Fin 5)) (x : originalSixChartRing K a) :
    originalSixPairFstPrincipalEquiv K a b
        (algebraMap (originalSixChartRing K a) (Localization.Away (originalSixPairFstDen K a b)) x) =
      (originalSixPairFstRing K a b).hom x := by
  cases a with
  | none =>
    cases b with
    | none => exact awayOneBack_reads (OldUPrincipal K) x
    | some j => rfl
  | some i =>
    cases b with
    | some j => rfl
    | none =>
      change sixthPivotToOldCommonEquiv K i ((pivotCommonLocalizationEquiv K i)
          (algebraMap (EAt K i) (Localization.Away (sixthPivotDenominator K i)) x)) =
        sixthPivotToOldCommonEquiv K i (sixthPivotDoubleRead K i x)
      exact congrArg (sixthPivotToOldCommonEquiv K i) ((pivotCommonLocalizationEquiv K i).commutes x)

#print axioms originalSixPairFstPrincipalEquiv
#print axioms originalSixPairFstPrincipalEquiv_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixChartActualPrincipalRings
