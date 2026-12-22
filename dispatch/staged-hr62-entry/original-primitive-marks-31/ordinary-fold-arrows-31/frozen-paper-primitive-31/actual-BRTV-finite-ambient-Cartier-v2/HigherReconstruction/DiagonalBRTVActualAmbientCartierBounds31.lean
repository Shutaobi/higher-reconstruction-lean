import HigherReconstruction.DiagonalBRTVNativeKRestriction31
import HigherReconstruction.DiagonalBRTVAffine
import HigherReconstruction.DiagonalBRTVCoh
import HigherReconstruction.FKVariable

/-! The actual affine coefficient restriction in BRTV/EP has a finite
free syzygy bound, uniformly on every term of the exact restricted
native bounded complex. This does not yet identify the two enhancements. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian
open FiniteQuotient.Recognition.Periodic (Bound)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

def brtvAmbientCoherent31 (C : Coh R) : Coh (P k I) where
  M := C.M
  mod := Module.compHom C.M s.π.toRingHom
  finite := restrictNativeFinite31 s C.M

def brtvAmbientCoherentMap31 {C D : Coh R} (f : C.M →ₗ[R] D.M) :
    (brtvAmbientCoherent31 s C).M →ₗ[P k I] (brtvAmbientCoherent31 s D).M :=
  restrictNativeMap31 s (M:=C.M) (N:=D.M) f

theorem brtvAmbientCoherentMap_read31 {C D : Coh R} (f : C.M →ₗ[R] D.M) (x : C.M) :
    brtvAmbientCoherentMap31 s (C:=C) (D:=D) f x = f x := by
  change restrictNativeMap31 s (M:=C.M) (N:=D.M) f x = f x
  exact restrictNativeMap_apply31 s f x

theorem brtvAmbientCoherent_F_zero31 (C : Coh R) (x : C.M) :
    (F • (show (brtvAmbientCoherent31 s C).M from x)) = 0 := by
  change (s.π F) • x = 0
  rw [s.kill,zero_smul]

variable [Fintype I]

/-- A single bound for all finite modules over the exact formal ambient
ring. Use the actual ordered coordinates, not any assumptions about
the relative or absolute singularity quotient. -/
theorem brtvRegularAmbientFiniteBound31 (a : Affine F)
    (M : Type u) [AddCommGroup M] [Module (P k I) M] [Module.Finite (P k I) M] :
    Bound (P k I) (Fintype.card I) M := by
  letI : IsLocalRing (P k I) := a.localRing
  letI : IsNoetherianRing (P k I) := a.regular.noetherian
  obtain ⟨l,hl,hgen,hreg⟩ := FiniteQuotient.Recognition.Periodic.Series.ambient k I
  have hp : Bound (P k I) l.length M :=
    FiniteQuotient.Recognition.Periodic.Depth.dimension l hgen hreg
  simpa only [hl] using hp

theorem brtvAmbientCoherent_bound31 (a : Affine F) (C : Coh R) :
    Bound (P k I) (Fintype.card I) (brtvAmbientCoherent31 s C).M :=
  brtvRegularAmbientFiniteBound31 a (brtvAmbientCoherent31 s C).M

theorem brtvAmbientRestriction_term_bound31 (a : Affine F) (A : BoundedCoh R) (i : ℤ) :
    Bound (P k I) (Fintype.card I) ((s.restrictNativeBounded31 A).cochain.X i) := by
  let X := s.restrictNativeBounded31 A
  letI : Module.Finite (P k I) (X.cochain.X i) := X.finiteTerm i
  exact brtvRegularAmbientFiniteBound31 a (X.cochain.X i)

#print axioms brtvAmbientCoherent31
#print axioms brtvAmbientCoherentMap_read31
#print axioms brtvAmbientCoherent_F_zero31
#print axioms brtvRegularAmbientFiniteBound31
#print axioms brtvAmbientCoherent_bound31
#print axioms brtvAmbientRestriction_term_bound31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
