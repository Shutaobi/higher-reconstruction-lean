import HigherReconstruction.DiagonalBRTVNativeKoszulCategory31
import HigherReconstruction.DiagonalBRTVNativeFirstQuasiReflection31

/-! The original native K first localization reflects quasi-isomorphism
on its actual raw arrows. Forget only the strict ε-action and use the
existing original bounded P-cohomology reflection; the underlying
cochain is definitionally the same. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] (F : P k I)

def nativeKoszulForget31 : KoszulBounded31 F ⥤ BoundedCoh (P k I) where
  obj A := A.base
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

theorem nativeKoszulForget_inverts31 :
    (quasi31 F).IsInvertedBy (nativeKoszulForget31 F ⋙ qAc (P k I)) := by
  intro A B f hf
  exact (quasiIso (P k I)).Q_inverts ((nativeKoszulForget31 F).map f) hf

def nativeKoszulDerivedForget31 : derived31 F ⥤ FirstDerived (P k I) :=
  Localization.Construction.lift _ (nativeKoszulForget_inverts31 F)

theorem nativeKoszulDerivedForget_fac31 :
    q31 F ⋙ nativeKoszulDerivedForget31 F = nativeKoszulForget31 F ⋙ qAc (P k I) :=
  Localization.Construction.fac _ _

theorem nativeKoszulDerivedForget_map31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    (nativeKoszulDerivedForget31 F).map ((q31 F).map f) =
      (qAc (P k I)).map ((nativeKoszulForget31 F).map f) :=
  eq_of_heq (Functor.hcongr_hom (nativeKoszulDerivedForget_fac31 F) f)

theorem nativeKoszul_q31_isIso_iff_quasi31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    IsIso ((q31 F).map f) ↔ quasi31 F f := by
  constructor
  · intro hf
    letI := hf
    have h : IsIso ((nativeKoszulDerivedForget31 F).map ((q31 F).map f)) := inferInstance
    rw [nativeKoszulDerivedForget_map31] at h
    exact nativeQuasi_of_qAc_isIso31 (P k I) ((nativeKoszulForget31 F).map f) h
  · exact q31_inverts (F:=F) f

#print axioms nativeKoszulForget31
#print axioms nativeKoszulDerivedForget_map31
#print axioms nativeKoszul_q31_isIso_iff_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
