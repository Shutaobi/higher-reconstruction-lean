import HigherReconstruction.DiagonalBRTVNativeFirstQuasiReflection31
import HigherReconstruction.DiagonalBRTVNativeKbQuasiPostCancel31
import HigherReconstruction.DiagonalBRTVNativeHomotopyPushoutQuasi31
import Mathlib.CategoryTheory.Localization.CalculusOfFractions

/-! A genuine left calculus of fractions on the existing K^b.
The Ore square comes from the same bounded homotopy pushout; the
cancellation from the literal two-cone argument. Thus equality in
the actual qAc is precisely native homotopy after a post-denominator. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
open DiagonalTower (Chain)
open NativePushout31 (pushout31 pushInA31 pushInB31 pushInB_quasi31 pushout_homotopy31)
universe u
variable (R : Type u) [CommRing R]

instance nativeWb_leftCalculus31 : (Wb R).HasLeftCalculusOfFractions where
  id_mem X := by
    apply (Wb_iff_isIso_derived31 R (𝟙 X)).mpr
    rw [CategoryTheory.Functor.map_id (kbToDerived R) X]
    infer_instance
  comp_mem f g hf hg := by
    haveI := (Wb_iff_isIso_derived31 R f).mp hf
    haveI := (Wb_iff_isIso_derived31 R g).mp hg
    apply (Wb_iff_isIso_derived31 R (f ≫ g)).mpr
    rw [Functor.map_comp]
    infer_instance
  exists_leftFraction := by
    intro X Y φ
    cases X with
    | mk A =>
      cases Y with
      | mk B =>
        obtain ⟨⟨Z⟩,s,hs,f,rfl⟩ := MorphismProperty.RightFraction.cases φ
        obtain ⟨s₀,rfl⟩ := (chainToKb R).map_surjective s
        obtain ⟨f₀,rfl⟩ := (chainToKb R).map_surjective f
        have hs₀ := (Wb_native_map_iff31 R s₀).mp hs
        let Z' := pushout31 (show Chain Z.cochain A.cochain from s₀) (show Chain Z.cochain B.cochain from f₀)
        let iA : A ⟶ Z' := pushInA31 s₀ f₀
        let iB : B ⟶ Z' := pushInB31 s₀ f₀
        have hB : (quasiIso R) iB := pushInB_quasi31 s₀ f₀ hs₀
        let ψ : (Wb R).LeftFraction ((chainToKb R).obj A) ((chainToKb R).obj B) := {
          Y' := (chainToKb R).obj Z'
          f := (chainToKb R).map iA
          s := (chainToKb R).map iB
          hs := (Wb_native_map_iff31 R iB).mpr hB }
        refine ⟨ψ,?_⟩
        change (chainToKb R).map f₀ ≫ (chainToKb R).map iB =
          (chainToKb R).map s₀ ≫ (chainToKb R).map iA
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact (chainToKb_map_eq_iff (f₀ ≫ iB) (s₀ ≫ iA)).mpr (pushout_homotopy31 s₀ f₀)
  ext := by
    intro X' X Y f g s hs he
    cases X' with
    | mk Z =>
      cases X with
      | mk A =>
        cases Y with
        | mk B =>
          obtain ⟨f₀,rfl⟩ := (chainToKb R).map_surjective f
          obtain ⟨g₀,rfl⟩ := (chainToKb R).map_surjective g
          obtain ⟨s₀,rfl⟩ := (chainToKb R).map_surjective s
          rw [← Functor.map_comp, ← Functor.map_comp] at he
          have h := (chainToKb_map_eq_iff (s₀ ≫ f₀) (s₀ ≫ g₀)).mp he
          obtain ⟨C,t,ht,hh⟩ := nativeQuasi_postcancel31 s₀ ((Wb_native_map_iff31 R s₀).mp hs) f₀ g₀ h
          refine ⟨(chainToKb R).obj C,(chainToKb R).map t,(Wb_native_map_iff31 R t).mpr ht,?_⟩
          rw [← Functor.map_comp, ← Functor.map_comp]
          exact (chainToKb_map_eq_iff (f₀ ≫ t) (g₀ ≫ t)).mpr hh

theorem qAc_map_eq_iff_postHomotopy31 {A B : BoundedCoh R} (f g : A ⟶ B) :
    (qAc R).map f = (qAc R).map g ↔
      ∃ (C : BoundedCoh R) (t : B ⟶ C), (quasiIso R) t ∧
        NativeHomotopic (A:=A) (B:=C) (f ≫ t) (g ≫ t) := by
  constructor
  · intro h
    have h' : (kbToDerived R).map ((chainToKb R).map f) =
        (kbToDerived R).map ((chainToKb R).map g) := by
      rw [kbToDerived_on_chain,kbToDerived_on_chain,h]
    letI : (kbToDerived R).IsLocalization (Wb R) := kbToDerived_isLocalization R
    obtain ⟨⟨C⟩,t,ht,he⟩ := (MorphismProperty.map_eq_iff_postcomp (kbToDerived R) (Wb R)
      ((chainToKb R).map f) ((chainToKb R).map g)).mp h'
    obtain ⟨t₀,rfl⟩ := (chainToKb R).map_surjective t
    rw [← Functor.map_comp,← Functor.map_comp] at he
    exact ⟨C,t₀,(Wb_native_map_iff31 R t₀).mp ht,
      (chainToKb_map_eq_iff (f ≫ t₀) (g ≫ t₀)).mp he⟩
  · rintro ⟨C,t,ht,h⟩
    haveI : IsIso ((qAc R).map t) := qAc_inverts t ht
    apply (cancel_mono ((qAc R).map t)).mp
    rw [← Functor.map_comp,← Functor.map_comp]
    exact qAc_eq_of_nativeHomotopy h

#print axioms nativeWb_leftCalculus31
#print axioms qAc_map_eq_iff_postHomotopy31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
