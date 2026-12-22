import D5GeoKMOriginalNativeVVOverWire

/-! The other exact old V-pivot projection descends to its own native
completed chart with the same lower map and the same original named
overlap ring. It is not a renamed copy of the first leg. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization
open OriginalRatioAmbient.HROriginalSecondPivotBands
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open HROriginalSecondChartOriginalSurface
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r s : Fin 5)

local instance originalNativeVVSecondPivotRing : CommRing (NativePivotAt c i s) :=
  Ideal.Quotient.commRing (nativePivotAtIdeal c i s)

private theorem originalNativeVVSecond_square :
    CommRingCat.ofHom (originalPivotSurfaceScalar K s) ≫
        CommRingCat.ofHom ((originalNativeVVOld c i r s).comp (originalSixPairSndRing K (some r) (some s)).hom) =
      CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2) ≫
        CommRingCat.ofHom (originalNativeVVBase c i r s) := by
  have h : (originalSixPairSndRing K (some r) (some s)).hom.comp (originalPivotSurfaceScalar K s) =
      originalSixSurfacePair K (some r) (some s) :=
    originalSixSurfacePair_snd K (some r) (some s)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  calc
    _ = originalNativeVVOld c i r s (originalSixSurfacePair K (some r) (some s) a) :=
      congrArg (fun q : HROriginalWireBase.Surface K →+* originalSixPairRing K (some r) (some s) =>
        originalNativeVVOld c i r s (q a)) h
    _ = _ := congrArg
      (fun q : CommRingCat.of (HROriginalWireBase.Surface K) ⟶ CommRingCat.of (OriginalNativeVV c i r s) =>
        q.hom a) (originalNativeVV_isPushout c i r s).w

def originalNativeVVSecond : NativePivotAt c i s →+* OriginalNativeVV c i r s :=
  ((originalFiveCompleted_isPushout_overWire c i s).desc
    (CommRingCat.ofHom ((originalNativeVVOld c i r s).comp (originalSixPairSndRing K (some r) (some s)).hom))
    (CommRingCat.ofHom (originalNativeVVBase c i r s)) (originalNativeVVSecond_square c i r s)).hom

theorem originalNativeVVSecond_old (x : EAt K s) :
    originalNativeVVSecond c i r s (residualNative c i s x) =
      originalNativeVVOld c i r s ((originalSixPairSndRing K (some r) (some s)).hom x) :=
  congrArg (fun f : CommRingCat.of (EAt K s) ⟶ CommRingCat.of (OriginalNativeVV c i r s) => f.hom x)
    ((originalFiveCompleted_isPushout_overWire c i s).inl_desc _ _ (originalNativeVVSecond_square c i r s))

theorem originalNativeVVSecond_completed :
    (originalNativeVVSecond c i r s).comp (originalFiveCompletedBase c i s) =
      originalNativeVVBase c i r s :=
  congrArg (fun f : CommRingCat.of (Local.BaseRing c) ⟶ CommRingCat.of (OriginalNativeVV c i r s) => f.hom)
    ((originalFiveCompleted_isPushout_overWire c i s).inr_desc _ _ (originalNativeVVSecond_square c i r s))

#print axioms originalNativeVVSecond_old
#print axioms originalNativeVVSecond_completed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
