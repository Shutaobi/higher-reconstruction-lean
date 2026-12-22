import HigherReconstruction.DiagonalBRTVNativeBoundedProjectiveAcyclicNullHom31
import HigherReconstruction.DiagonalBRTVNativeMinusOneBoundaryHomotopy31
import HigherReconstruction.DiagonalBRTVNativeConeRelativeLiftEquations31
import HigherReconstruction.DiagonalBRTVNativeDerivedPerfectConesOfProjectiveMaps31

/-! Internal projective-source Hom lifting in the actual qAc.
Null-homotope the true inclusion into the true acyclic denominator
cone; attach the native source/target columns to get a strict lift,
then clear the existing actual left denominator. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open DiagonalTower (Chain)
open NativeHomotopy (qAc_eq_of_nativeHomotopy)
universe u
variable {R : Type u} [CommRing R] {P A B : BoundedCoh R}

theorem nativeProjective_lift_quasi_after_qAc31 (hP : NativeBoundedProjective31 P)
    (s : A ⟶ B) (hs : (quasiIso R) s) (g : P ⟶ B) :
    ∃ f : P ⟶ A, (qAc R).map (f ≫ s) = (qAc R).map g := by
  let z := ofChain (A:=A) (B:=B) s
  let v := ofChain (A:=P) (B:=B) g
  let i := compose (NativeCone31.targetIn z.val z.property) v.val
  have hi : delta 0 i = 0 := nativeConeRelativeLift_inclusion_closed31 z.val z.property v.val v.property
  obtain ⟨H,hH⟩ := boundedAcyclic_projectiveSource_nullHom31
    (A:=chainCone31 s) ((chainCone31_acyclic_iff s).mpr hs) hP i hi
  let w := compose (NativeCone31.sourceOut z.val z.property) H
  have hw : delta 0 w = 0 := nativeConeRelativeLift_source_closed31 z.val z.property v.val H hH
  let f : P ⟶ A := chainFromCycle w hw
  have ef : (show Chain P.cochain B.cochain from f ≫ s).app = compose z.val w := ofChain_comp s f
  have eh : delta (-1) (compose (NativeCone31.targetOut z.val z.property) H) =
      (show Chain P.cochain B.cochain from g).app -
        (show Chain P.cochain B.cochain from f ≫ s).app :=
    (nativeConeRelativeLift_target_boundary31 z.val z.property v.val H hH).trans
      (congrArg (fun x : Homogeneous P B 0 => v.val - x) ef.symm)
  exact ⟨f,(qAc_eq_of_nativeHomotopy (nativeHomotopic_of_minusOneBoundary31 g
    (f ≫ s) (compose (NativeCone31.targetOut z.val z.property) H) eh)).symm⟩

theorem nativeBoundedProjectiveQAcHomOnto_actual31 :
    NativeBoundedProjectiveQAcHomOnto31 R := by
  intro P A hP x
  obtain ⟨B,g,s,hs,e⟩ := NativeLeftRoof31.every_arrow_has_native_left_roof x
  obtain ⟨f,hf⟩ := nativeProjective_lift_quasi_after_qAc31 hP s hs g
  letI : IsIso ((qAc R).map s) := qAc_inverts s hs
  refine ⟨f,(cancel_mono ((qAc R).map s)).mp ?_⟩
  exact ((qAc R).map_comp f s).symm.trans (hf.trans e.symm)

#print axioms nativeProjective_lift_quasi_after_qAc31
#print axioms nativeBoundedProjectiveQAcHomOnto_actual31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
