import HigherReconstruction.DiagonalBRTVNativeIntegralShiftChain31
import HigherReconstruction.DiagonalBRTVNativePerfectPullback31

/-! Arbitrary native integral shifts preserve the existing perfect
pullback criterion using the same first localization, not an axiomatized
shift closure in the word model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]

theorem nativeShiftProjective31 (n : ℤ) {P : BoundedCoh R} (hP : NativeBoundedProjective31 P) :
    NativeBoundedProjective31 (nativeShift31 P n) :=
  fun i => hP (i+n)

def nativeShiftBoundedFunctor31 (R : Type u) [CommRing R] (n : ℤ) :
    BoundedCoh R ⥤ BoundedCoh R where
  obj X := nativeShift31 X n
  map f := nativeShiftChain31 f n
  map_id _ := rfl
  map_comp _ _ := rfl

theorem nativeShiftDerived_inverts31 (n : ℤ) :
    (quasiIso R).IsInvertedBy (nativeShiftBoundedFunctor31 R n ⋙ qAc R) := by
  intro A B f hf
  change IsIso ((qAc R).map (nativeShiftChain31 f n))
  exact qAc_inverts (nativeShiftChain31 f n) (nativeShiftChain31_quasi f n hf)

def nativeShiftDerivedFunctor31 (R : Type u) [CommRing R] (n : ℤ) :
    FirstDerived R ⥤ FirstDerived R :=
  qAcLift (nativeShiftBoundedFunctor31 R n ⋙ qAc R) (nativeShiftDerived_inverts31 n)

def nativeShiftDerivedObjIso31 (n : ℤ) (A : BoundedCoh R) :
    (nativeShiftDerivedFunctor31 R n).obj ((qAc R).obj A) ≅ (qAc R).obj (nativeShift31 A n) :=
  eqToIso (congrArg (fun F : BoundedCoh R ⥤ FirstDerived R => F.obj A)
    (qAc_lift_fac (nativeShiftBoundedFunctor31 R n ⋙ qAc R) (nativeShiftDerived_inverts31 n)))

theorem nativePerfectK_shift31 (n : ℤ) {A : BoundedCoh R} (hA : nativePerfectK31 R A) :
    nativePerfectK31 R (nativeShift31 A n) := by
  obtain ⟨P,hP,⟨i⟩⟩ := hA
  exact ⟨nativeShift31 P n,nativeShiftProjective31 n hP,⟨
    (nativeShiftDerivedObjIso31 n P).symm.trans
      (((nativeShiftDerivedFunctor31 R n).mapIso i).trans (nativeShiftDerivedObjIso31 n A))⟩⟩

#print axioms nativeShiftProjective31
#print axioms nativeShiftDerived_inverts31
#print axioms nativePerfectK_shift31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
