import HigherReconstruction.DiagonalBRTVNativeStalkSESConeProjection31
import HigherReconstruction.DiagonalBRTVStalkFreeBoundResolution31
import HigherReconstruction.DiagonalBRTVNativeChainConeSourceProjectionPerfect31
import HigherReconstruction.DiagonalBRTVNativeChainConeShiftIso31
import HigherReconstruction.DiagonalBRTVNativeShiftedRawConnectingRoof31
import HigherReconstruction.DiagonalBRTVNativeStalkZeroShiftIso31

/-! One negative-shift step for an arbitrary coherent stalk on the same
native second quotient. The two raw roof legs are the actual cone
projection to the given quotient and the signed source projection to
the kernel stalk shifted by one. After shifting both legs by minus one,
the latter target is compared with the exact unshifted kernel stalk.
No shift on the second quotient or MCM assertion is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory SYStalk.StalkBounded
universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

def actualNativeFreeCoverKernel31 (M : Coh R) {m : ℕ}
    (p : (Fin m → R) →ₗ[R] M.M) : Coh R where
  M := LinearMap.ker p
  finite := by infer_instance

def actualNativeFreeCoverStalkNegOneQPerfIso31 (M : Coh R) {m : ℕ}
    (p : (Fin m → R) →ₗ[R] M.M) (hp : Function.Surjective p) :
    (qPerf31 R).obj ((qAc R).obj (nativeShift31 (object M) (-1))) ≅
      (qPerf31 R).obj ((qAc R).obj (object (actualNativeFreeCoverKernel31 M p))) := by
  let E : Coh R := {M := Fin m → R}
  let K : Coh R := actualNativeFreeCoverKernel31 M p
  let i : K.M →ₗ[R] E.M := (LinearMap.ker p).subtype
  have hp₀ (x : K.M) : p (i x) = 0 := x.property
  let j : object K ⟶ object E := SYStalk.StalkComplex.morphism (M:=K) (N:=E) i
  let v : chainCone31 j ⟶ object M :=
    ordinaryStalkConeProjection31 (A:=K) (B:=E) (C:=M) i p hp₀
  have hv : (quasiIso R) v :=
    ordinaryStalkConeProjection_quasi31 (A:=K) (B:=E) (C:=M) i p hp₀
      Subtype.val_injective hp (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
  let w : chainCone31 j ⟶ nativeShift31 (object K) 1 :=
    actualNativeChainConeSourceProjection31 j
  letI : Module.Projective R E.M := inferInstanceAs (Module.Projective R (Fin m → R))
  have hE : NativeBoundedProjective31 (object E) := actualStalkProjectiveTerms31 E
  have hw : nativePerfectK31 R (chainCone31 w) :=
    actualNativeChainConeSourceProjection_perfect31 j hE
  have hwShift : (perfectCone31 R) ((nativeShiftBoundedFunctor31 R (-1)).map w) := by
    change nativePerfectK31 R (chainCone31 (actualNativeConeShiftMap31 w (-1)))
    exact (nativePerfectK31_iff_of_derivedIso
      ((qAc R).mapIso (actualNativeChainConeShiftIso31 w (-1)))).mpr
        (nativePerfectK_shift31 (-1) hw)
  let zeroIndex : nativeShift31 (object K) ((-1 : ℤ)+1) ≅ nativeShift31 (object K) 0 :=
    eqToIso (congrArg (fun r : ℤ => nativeShift31 (object K) r)
      (show (-1 : ℤ)+1 = 0 by decide))
  let z : nativeShift31 (nativeShift31 (object K) 1) (-1) ≅ object K :=
    actualNativeStalkShiftOneThenIso31 K (-1) ≪≫ zeroIndex ≪≫
      (actualNativeStalkZeroShiftIso31 K).symm
  let e := (qAc R).mapIso z
  let d : (qAc R).obj (nativeShift31 (object M) (-1)) ⟶ (qAc R).obj (object K) :=
    actualNativeShiftedRawConnectingRoof31 v w (-1) hv ≫ e.hom
  letI : IsIso ((qPerf31 R).map d) :=
    actualNativeShiftedRawConnectingRoof_postIso_qPerfIsIso31 v w (-1) hv hwShift e
  exact asIso ((qPerf31 R).map d)

#print axioms actualNativeFreeCoverKernel31
#print axioms actualNativeFreeCoverStalkNegOneQPerfIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
