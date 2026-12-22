import HigherReconstruction.DiagonalBRTVNativeChainConeShiftIso31
import HigherReconstruction.DiagonalBRTVNativePerfectIntegralShift31

/-! The actual native signed shift by one passes through the same
ordinary qAc and qPerf localizations. Use the literal shifted-cone
isomorphism and preserve the chosen cone, not an arbitrary derived
representative. No triangulated structure is supplied here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeQPerfShiftOne_perfectCone31 {A B : BoundedCoh R} (f : A ⟶ B)
    (hf : (perfectCone31 R) f) :
    (perfectCone31 R) ((nativeShiftBoundedFunctor31 R 1).map f) := by
  have h : nativePerfectK31 R (chainCone31 f) := hf
  have hs : nativePerfectK31 R (nativeShift31 (chainCone31 f) 1) := nativePerfectK_shift31 1 h
  let e := (qAc R).mapIso (actualNativeChainConeShiftIso31 f 1)
  exact (nativePerfectK31_iff_of_derivedIso e).mpr hs

private theorem actualNativeQAcShiftOne_eq31 (R : Type u) [CommRing R] :
    qAc R ⋙ nativeShiftDerivedFunctor31 R 1 =
      nativeShiftBoundedFunctor31 R 1 ⋙ qAc R :=
  qAc_lift_fac (nativeShiftBoundedFunctor31 R 1 ⋙ qAc R) (nativeShiftDerived_inverts31 1)

theorem actualNativeQPerfShiftOne_inverts31 (R : Type u) [CommRing R] :
    (perfectCone31 R).IsInvertedBy
      (qAc R ⋙ (nativeShiftDerivedFunctor31 R 1 ⋙ qPerf31 R)) := by
  rw [← Functor.assoc, actualNativeQAcShiftOne_eq31 R]
  intro A B f hf
  exact qPerf31_inverts_native ((nativeShiftBoundedFunctor31 R 1).map f)
    (actualNativeQPerfShiftOne_perfectCone31 f hf)

def actualNativeQPerfShiftOne31 (R : Type u) [CommRing R] :
    SecondDerived31 R ⥤ SecondDerived31 R :=
  qPerfLift31 (nativeShiftDerivedFunctor31 R 1 ⋙ qPerf31 R)
    (actualNativeQPerfShiftOne_inverts31 R)

theorem actualNativeQPerfShiftOne_fac31 (R : Type u) [CommRing R] :
    qPerf31 R ⋙ actualNativeQPerfShiftOne31 R =
      nativeShiftDerivedFunctor31 R 1 ⋙ qPerf31 R :=
  qPerf_lift_fac31 (nativeShiftDerivedFunctor31 R 1 ⋙ qPerf31 R)
    (actualNativeQPerfShiftOne_inverts31 R)

def actualNativeDoubleQuotientShiftOneFacIso31 (R : Type u) [CommRing R] :
    (qAc R ⋙ qPerf31 R) ⋙ actualNativeQPerfShiftOne31 R ≅
      nativeShiftBoundedFunctor31 R 1 ⋙ (qAc R ⋙ qPerf31 R) :=
  eqToIso (calc
    _ = qAc R ⋙ (qPerf31 R ⋙ actualNativeQPerfShiftOne31 R) := Functor.assoc _ _ _
    _ = qAc R ⋙ (nativeShiftDerivedFunctor31 R 1 ⋙ qPerf31 R) :=
      congrArg (fun G : FirstDerived R ⥤ SecondDerived31 R => qAc R ⋙ G)
        (actualNativeQPerfShiftOne_fac31 R)
    _ = (qAc R ⋙ nativeShiftDerivedFunctor31 R 1) ⋙ qPerf31 R :=
      (Functor.assoc _ _ _).symm
    _ = (nativeShiftBoundedFunctor31 R 1 ⋙ qAc R) ⋙ qPerf31 R :=
      congrArg (fun G : BoundedCoh R ⥤ FirstDerived R => G ⋙ qPerf31 R)
        (actualNativeQAcShiftOne_eq31 R)
    _ = _ := Functor.assoc _ _ _)

def actualNativeDoubleQuotientShiftOneConeIso31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (actualNativeQPerfShiftOne31 R).obj ((qAc R ⋙ qPerf31 R).obj (chainCone31 f)) ≅
      (qAc R ⋙ qPerf31 R).obj (chainCone31 ((nativeShiftBoundedFunctor31 R 1).map f)) :=
  (actualNativeDoubleQuotientShiftOneFacIso31 R).app (chainCone31 f) ≪≫
    ((qAc R ⋙ qPerf31 R).mapIso (actualNativeChainConeShiftIso31 f 1)).symm

#print axioms actualNativeQPerfShiftOne_perfectCone31
#print axioms actualNativeQPerfShiftOne_inverts31
#print axioms actualNativeQPerfShiftOne_fac31
#print axioms actualNativeDoubleQuotientShiftOneFacIso31
#print axioms actualNativeDoubleQuotientShiftOneConeIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
