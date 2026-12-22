import HigherReconstruction.DiagonalBRTVNativePerfectPullback31

/-! Typed stalk and finite-submodule inputs in the existing bounded model.
A finite-submodule label keeps the actual subtype and its scalar actions. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded

open BoundedCoh
universe u
variable {R : Type u} [CommRing R]

def boothCohOfSubmodule31 {X : Type u} [AddCommGroup X] [Module R X]
    (P : Submodule R X) (hP : Module.Finite R P) : Coh R where
  M := P
  finite := hP

theorem boothNativeProjectiveStalk31 (A : Coh R) (hA : Module.Projective R A.M) :
    NativeBoundedProjective31 (object A) := by
  intro i
  by_cases hi : i = 0
  · subst i
    exact hA
  · let V := (object A).cochain.X i
    have hV : Subsingleton V := StalkComplex.nonzero_degree_trivial A i hi
    let q : V →ₗ[R] R := 0
    let r : R →ₗ[R] V := 0
    have e : r.comp q = (LinearMap.id : V →ₗ[R] V) :=
      LinearMap.ext (fun _ => @Subsingleton.elim V hV _ _)
    exact Module.Projective.of_split q r e

#print axioms boothCohOfSubmodule31
#print axioms boothNativeProjectiveStalk31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded
