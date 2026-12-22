import HigherReconstruction.DiagonalBRTVNativeProjectivePostQuasiReflectsHomotopy31
import HigherReconstruction.DiagonalBRTVNativeBoundedProjectiveLiftOfAcyclicCone31

/-! The exact K^b→qAc functor is bijective on Hom from each original
bounded finite projective complex. Same maps, original localization,
and no substituted category or external lifting premise. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open NativeHomotopy (NativeHomotopic chainToKb kbToDerived kbToDerived_on_chain
  chainToKb_map_eq_iff qAc_eq_of_nativeHomotopy qAc_map_eq_iff_postHomotopy31)
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeProjectiveQAc_eq_iff_homotopy31 {P A : BoundedCoh R}
    (hP : NativeBoundedProjective31 P) (f g : P ⟶ A) :
    (qAc R).map f = (qAc R).map g ↔ NativeHomotopic (A:=P) (B:=A) f g := by
  constructor
  · intro h
    obtain ⟨B,s,hs,hsg⟩ := (qAc_map_eq_iff_postHomotopy31 (R:=R) f g).mp h
    exact actualNativeProjectivePostQuasiReflectsHomotopy31 hP s hs f g hsg
  · exact qAc_eq_of_nativeHomotopy

theorem actualNativeKbToDerived_bijective_projectiveSource31 {P A : BoundedCoh R}
    (hP : NativeBoundedProjective31 P) :
    Function.Bijective (fun a : (chainToKb R).obj P ⟶ (chainToKb R).obj A =>
      (kbToDerived R).map a) := by
  constructor
  · intro f g h
    obtain ⟨f₀,rfl⟩ := (chainToKb R).map_surjective f
    obtain ⟨g₀,rfl⟩ := (chainToKb R).map_surjective g
    change (kbToDerived R).map ((chainToKb R).map f₀) =
      (kbToDerived R).map ((chainToKb R).map g₀) at h
    rw [kbToDerived_on_chain,kbToDerived_on_chain] at h
    exact (chainToKb_map_eq_iff f₀ g₀).mpr ((actualNativeProjectiveQAc_eq_iff_homotopy31 hP f₀ g₀).mp h)
  · intro a
    obtain ⟨f,hf⟩ := (nativeBoundedProjectiveQAcHomOnto_of_Stacks0649_31
      (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R)) hP a
    exact ⟨(chainToKb R).map f, (kbToDerived_on_chain f).trans hf⟩

#print axioms actualNativeProjectiveQAc_eq_iff_homotopy31
#print axioms actualNativeKbToDerived_bijective_projectiveSource31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
