import HigherReconstruction.DiagonalBRTVNativeBoundedFreeRetract31
import HigherReconstruction.DiagonalBRTVActualFibreFreeCoordsPi31

/-! Lift every differential of the actual bounded finite free retract
along the original surjective π, using projectivity of the finite
free P source. No lift is assumed to square to zero. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable {A : BoundedCoh R} (e : NativeBoundedFreeFrames31 A)
set_option maxRecDepth 4300

abbrev nativeBoundedFreeLiftTerm31 {k I : Type u} [Field k]
    {R : Type u} [CommRing R] {A : BoundedCoh R} (e : NativeBoundedFreeFrames31 A) (i : ℤ) :=
  Fin (e i).rank → P k I

def nativePiRestrictLinear31 {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) :
    letI : Module (P k I) M := Module.compHom M s.π.toRingHom
    letI : Module (P k I) N := Module.compHom N s.π.toRingHom
    M →ₗ[P k I] N := by
  letI : Module (P k I) M := Module.compHom M s.π.toRingHom
  letI : Module (P k I) N := Module.compHom N s.π.toRingHom
  refine ⟨f.toAddMonoidHom,?_⟩
  intro a x
  change f (s.π a • x) = s.π a • f x
  exact f.map_smul _ _

def nativeFreeLiftPiD31 (i : ℤ) :
    letI : Module (P k I) ((nativeBoundedFreeFrameComplex31 e).cochain.X (i+1)) :=
      Module.compHom _ s.π.toRingHom
    nativeBoundedFreeLiftTerm31 (k:=k) (I:=I) e i →ₗ[P k I]
      (nativeBoundedFreeFrameComplex31 e).cochain.X (i+1) := by
  letI : Module (P k I) ((nativeBoundedFreeFrameComplex31 e).cochain.X (i+1)) :=
    Module.compHom _ s.π.toRingHom
  exact (nativePiRestrictLinear31 s ((nativeBoundedFreeFrameComplex31 e).cochain.d i)).comp
    (nativeFibreFreeCoordsPi31 s (Fin (e i).rank))

private theorem nativeFreeLiftD_exists31 (i : ℤ) :
    ∃ D : nativeBoundedFreeLiftTerm31 (k:=k) (I:=I) e i →ₗ[P k I]
        nativeBoundedFreeLiftTerm31 (k:=k) (I:=I) e (i+1),
      (nativeFibreFreeCoordsPi31 s (Fin (e (i+1)).rank)).comp D = nativeFreeLiftPiD31 s e i := by
  letI : Module (P k I) (Fin (e (i+1)).rank → R) := Module.compHom _ s.π.toRingHom
  letI : Module.Projective (P k I) (nativeBoundedFreeLiftTerm31 (k:=k) (I:=I) e i) :=
    inferInstanceAs (Module.Projective (P k I) (Fin (e i).rank → P k I))
  exact Module.projective_lifting_property (nativeFibreFreeCoordsPi31 s (Fin (e (i+1)).rank))
    (nativeFreeLiftPiD31 s e i) (nativeFibreFreeCoordsPi_surj31 s)

def nativeFreeLiftD31 (i : ℤ) :
    nativeBoundedFreeLiftTerm31 (k:=k) (I:=I) e i →ₗ[P k I]
      nativeBoundedFreeLiftTerm31 (k:=k) (I:=I) e (i+1) :=
  Classical.choose (nativeFreeLiftD_exists31 s e i)

theorem nativeFreeLiftD_pi31 (i : ℤ) (x : nativeBoundedFreeLiftTerm31 (k:=k) (I:=I) e i) :
    nativeFibreFreeCoordsPi31 s (Fin (e (i+1)).rank) (nativeFreeLiftD31 s e i x) =
      (nativeBoundedFreeFrameComplex31 e).cochain.d i (nativeFibreFreeCoordsPi31 s (Fin (e i).rank) x) := by
  letI : Module (P k I) (Fin (e (i+1)).rank → R) := Module.compHom _ s.π.toRingHom
  exact LinearMap.congr_fun (Classical.choose_spec (nativeFreeLiftD_exists31 s e i)) x

theorem nativeFreeLiftD_sq_pi_zero31 (i : ℤ) (x : nativeBoundedFreeLiftTerm31 (k:=k) (I:=I) e i) :
    nativeFibreFreeCoordsPi31 s (Fin (e ((i+1)+1)).rank)
      (nativeFreeLiftD31 s e (i+1) (nativeFreeLiftD31 s e i x)) = 0 := by
  rw [nativeFreeLiftD_pi31,nativeFreeLiftD_pi31,(nativeBoundedFreeFrameComplex31 e).cochain.dd]

#print axioms nativeFreeLiftD31
#print axioms nativeFreeLiftD_pi31
#print axioms nativeFreeLiftD_sq_pi_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
