import HigherReconstruction.DiagonalBRTVNativeFreeCoverStalkNegOneQPerfIso31
import HigherReconstruction.DiagonalBRTVNativeStalkSuccessiveShiftIso31

/-! Shift the two actual raw legs attached to the same finite-free
surjection p. Their source is the original cone of its kernel
inclusion, and the target normalization is the original stalk
successive-shift iso. The first-derived arrow is retained; no functorial
shift of the second localization is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory SYStalk.StalkBounded
universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

def actualNativeFreeCoverStalkShiftedRoof31 (M : Coh R) {m : ℕ}
    (p : (Fin m → R) →ₗ[R] M.M) (hp : Function.Surjective p) (r : ℤ) :
    {d : (qAc R).obj (nativeShift31 (object M) r) ⟶
        (qAc R).obj (nativeShift31 (object (actualNativeFreeCoverKernel31 M p)) (r+1)) //
      IsIso ((qPerf31 R).map d)} := by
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
  have hwShift : (perfectCone31 R) ((nativeShiftBoundedFunctor31 R r).map w) := by
    change nativePerfectK31 R (chainCone31 (actualNativeConeShiftMap31 w r))
    exact (nativePerfectK31_iff_of_derivedIso
      ((qAc R).mapIso (actualNativeChainConeShiftIso31 w r))).mpr
        (nativePerfectK_shift31 r hw)
  let e := (qAc R).mapIso (actualNativeStalkShiftOneThenIso31 K r)
  let d : (qAc R).obj (nativeShift31 (object M) r) ⟶
      (qAc R).obj (nativeShift31 (object K) (r+1)) :=
    actualNativeShiftedRawConnectingRoof31 v w r hv ≫ e.hom
  exact ⟨d, actualNativeShiftedRawConnectingRoof_postIso_qPerfIsIso31 v w r hv hwShift e⟩

def actualNativeFreeCoverStalkShiftStepQPerfIso31 (M : Coh R) {m : ℕ}
    (p : (Fin m → R) →ₗ[R] M.M) (hp : Function.Surjective p) (r : ℤ) :
    (qPerf31 R).obj ((qAc R).obj (nativeShift31 (object M) r)) ≅
      (qPerf31 R).obj ((qAc R).obj
        (nativeShift31 (object (actualNativeFreeCoverKernel31 M p)) (r+1))) := by
  let d := actualNativeFreeCoverStalkShiftedRoof31 M p hp r
  letI : IsIso ((qPerf31 R).map d.val) := d.property
  exact asIso ((qPerf31 R).map d.val)

theorem actualNativeFreeCoverStalkShiftStepQPerfIso_hom31 (M : Coh R) {m : ℕ}
    (p : (Fin m → R) →ₗ[R] M.M) (hp : Function.Surjective p) (r : ℤ) :
    (actualNativeFreeCoverStalkShiftStepQPerfIso31 M p hp r).hom =
      (qPerf31 R).map (actualNativeFreeCoverStalkShiftedRoof31 M p hp r).val := rfl

#print axioms actualNativeFreeCoverStalkShiftedRoof31
#print axioms actualNativeFreeCoverStalkShiftStepQPerfIso31
#print axioms actualNativeFreeCoverStalkShiftStepQPerfIso_hom31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
