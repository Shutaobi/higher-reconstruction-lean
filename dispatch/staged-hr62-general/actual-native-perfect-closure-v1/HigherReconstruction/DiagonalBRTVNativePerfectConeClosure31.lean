import HigherReconstruction.DiagonalBRTVNativeProjectiveLiftQuasi31
import HigherReconstruction.DiagonalBRTVNativeFirstQuasiReflection31
import HigherReconstruction.DiagonalBRTVNativeLeftRoof31
import HigherReconstruction.DiagonalBRTVNativeDerivedConeHomotopySquare31

/-! Genuine bounded-projective representatives of native perfect
complexes can be connected by a literal forward quasi-isomorphism,
and the original cone of any actual chain map between perfect
complexes is perfect. The proof uses the same qAc, the actual raw
quasi lifting, and the checked homotopy-square cone matrix. It does
not claim arbitrary derived retract closure. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open NativeHomotopy (native_symm qAc_eq_of_nativeHomotopy)
open NativeLeftRoof31 (every_arrow_has_native_left_roof)
universe u
variable {R : Type u} [CommRing R]

theorem nativePerfectK_actual_projective_quasi31 (A : BoundedCoh R) (hA : nativePerfectK31 R A) :
    ∃ (P : BoundedCoh R), NativeBoundedProjective31 P ∧ ∃ (s : P ⟶ A), (quasiIso R) s := by
  obtain ⟨P,hP,⟨e⟩⟩ := hA
  obtain ⟨Z,u,v,hv,huv⟩ := every_arrow_has_native_left_roof (A:=P) (B:=A) e.hom
  obtain ⟨s,hs⟩ := nativeProjective_lift_quasi31 hP v hv u
  have he : (qAc R).map s = e.hom := by
    letI : IsIso ((qAc R).map v) := qAc_inverts v hv
    apply (cancel_mono ((qAc R).map v)).mp
    rw [← Functor.map_comp, ← qAc_eq_of_nativeHomotopy hs,huv]
  refine ⟨P,hP,s,nativeQuasi_of_qAc_isIso31 R s ?_⟩
  rw [he]
  infer_instance

theorem nativeChainCone_projective31 {P Q : BoundedCoh R} (f : P ⟶ Q)
    (hP : NativeBoundedProjective31 P) (hQ : NativeBoundedProjective31 Q) :
    NativeBoundedProjective31 (chainCone31 f) := by
  intro i
  letI : Module.Projective R (Q.cochain.X i) := hQ i
  letI : Module.Projective R (P.cochain.X (i+1)) := hP (i+1)
  change Module.Projective R (Q.cochain.X i × P.cochain.X (i+1))
  infer_instance

theorem nativePerfectK31_chainCone_of_perfect31 {A B : BoundedCoh R} (f : A ⟶ B)
    (hA : nativePerfectK31 R A) (hB : nativePerfectK31 R B) :
    nativePerfectK31 R (chainCone31 f) := by
  obtain ⟨P,hP,p,hp⟩ := nativePerfectK_actual_projective_quasi31 A hA
  obtain ⟨Q,hQ,q,hq⟩ := nativePerfectK_actual_projective_quasi31 B hB
  obtain ⟨g,hg⟩ := nativeProjective_lift_quasi31 hP q hq (p ≫ f)
  obtain ⟨e⟩ := nativeChainCone_iso_of_homotopySquare31 g f p q (native_symm hg) hp hq
  exact (nativePerfectK31_iff_of_derivedIso e).mp
    (nativePerfectK31_of_projective (nativeChainCone_projective31 g hP hQ))

#print axioms nativePerfectK_actual_projective_quasi31
#print axioms nativePerfectK31_chainCone_of_perfect31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
