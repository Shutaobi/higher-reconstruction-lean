import HigherReconstruction.DiagonalBRTVNativeKbLocalization
import HigherReconstruction.DiagonalBRTVCWBoundedTheta
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! The original first-derived localization reflects quasi-isomorphism
on its actual native arrows. Use the real native R-cohomology functor
in each degree, not a claim about a different external derived model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open DiagonalTower (Chain Quasi)
open DiagonalClasses (H cls exacts onH onH_bij)
open SYStalk.BoundedTheta (quasi_iff_native_cohomology)
universe u
variable (R : Type u) [CommRing R]

def nativeOrdinaryCohomology31 (n : ℤ) : BoundedCoh R ⥤ ModuleCat.{u} R where
  obj A := ModuleCat.of R (H A.cochain n)
  map {A B} f := ModuleCat.ofHom (onH (show Chain A.cochain B.cochain from f) n)
  map_id A := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a,rfl⟩ := (exacts A.cochain n).mkQ_surjective x
    rfl
  map_comp {A B C} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a,rfl⟩ := (exacts A.cochain n).mkQ_surjective x
    rfl

theorem nativeOrdinaryCohomology_inverts31 (n : ℤ) :
    (quasiIso R).IsInvertedBy (nativeOrdinaryCohomology31 R n) := by
  intro A B f hf
  let e := LinearEquiv.ofBijective (onH (show Chain A.cochain B.cochain from f) n) (onH_bij _ hf n)
  change IsIso e.toModuleIso.hom
  exact e.toModuleIso.isIso_hom

def nativeOrdinaryCohomologyAfterAc31 (n : ℤ) : FirstDerived R ⥤ ModuleCat.{u} R :=
  qAcLift (nativeOrdinaryCohomology31 R n) (nativeOrdinaryCohomology_inverts31 R n)

theorem nativeOrdinaryCohomologyAfterAc_map31 (n : ℤ) {A B : BoundedCoh R} (f : A ⟶ B) :
    (nativeOrdinaryCohomologyAfterAc31 R n).map ((qAc R).map f) =
      (nativeOrdinaryCohomology31 R n).map f :=
  qAc_lift_map _ (nativeOrdinaryCohomology_inverts31 R n) f

theorem nativeQuasi_of_qAc_isIso31 {A B : BoundedCoh R} (f : A ⟶ B)
    (h : IsIso ((qAc R).map f)) : (quasiIso R) f := by
  apply (quasi_iff_native_cohomology (show Chain A.cochain B.cochain from f)).mpr
  intro n
  letI : IsIso ((qAc R).map f) := h
  letI : IsIso ((nativeOrdinaryCohomology31 R n).map f) := by
    rw [← nativeOrdinaryCohomologyAfterAc_map31 R n f]
    infer_instance
  exact (asIso ((nativeOrdinaryCohomology31 R n).map f)).toLinearEquiv.bijective

namespace NativeHomotopy

theorem Wb_iff_isIso_derived31 {X Y : Kbounded R} (f : X ⟶ Y) :
    (Wb R) f ↔ IsIso ((kbToDerived R).map f) := by
  constructor
  · exact kbToDerived_inverts R f
  · intro h
    cases X with
    | mk A =>
      cases Y with
      | mk B =>
        obtain ⟨s,rfl⟩ := (chainToKb R).map_surjective f
        rw [kbToDerived_on_chain] at h
        exact (quasiIso R).map_mem_map (chainToKb R) s (nativeQuasi_of_qAc_isIso31 R s h)

theorem Wb_native_map_iff31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (Wb R) ((chainToKb R).map f) ↔ (quasiIso R) f := by
  constructor
  · intro h
    have he := (Wb_iff_isIso_derived31 R ((chainToKb R).map f)).mp h
    rw [kbToDerived_on_chain] at he
    exact nativeQuasi_of_qAc_isIso31 R f he
  · exact (quasiIso R).map_mem_map (chainToKb R) f

#print axioms nativeQuasi_of_qAc_isIso31
#print axioms Wb_iff_isIso_derived31
#print axioms Wb_native_map_iff31
end NativeHomotopy
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
