import HigherReconstruction.DiagonalBRTVNativeFirstQuasiReflection31
import HigherReconstruction.DiagonalBRTVNativeVerdierClass31
import HigherReconstruction.DiagonalBRTVNativePerfectConeQuasi31

/-! Every iso (hence every identity) belongs to the genuine derived
perfect-cone denominators. The proof uses the same native roof and
reflection of qAc maps, not a saturation axiom for the second quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

theorem nativeDerivedPerfectCone_iso_mem31 {X Y : FirstDerived R} (f : X ⟶ Y) [IsIso f] :
    (perfectConeDerived31 R) f := by
  obtain ⟨A,B,g,⟨e⟩⟩ := derived_arrow_iso_native31 f
  letI : IsIso e.hom.left := (Arrow.leftFunc.mapIso e).isIso_hom
  letI : IsIso e.inv.right := (Arrow.rightFunc.mapIso e).isIso_inv
  have hf : (qAc R).map g = e.hom.left ≫ f ≫ e.inv.right := Arrow.iso_w' e.symm
  have hIso : IsIso ((qAc R).map g) := by
    rw [hf]
    infer_instance
  have hg : (quasiIso R) g := nativeQuasi_of_qAc_isIso31 R g hIso
  have hCone : (perfectCone31 R) g :=
    nativePerfectK31_of_acyclic (chainCone31 g) ((chainCone31_acyclic_iff g).mpr hg)
  exact ⟨A,B,g,hCone,⟨e⟩⟩

theorem nativeDerivedPerfectCone_id_mem31 (X : FirstDerived R) :
    (perfectConeDerived31 R) (𝟙 X) := nativeDerivedPerfectCone_iso_mem31 (𝟙 X)

#print axioms nativeDerivedPerfectCone_iso_mem31
#print axioms nativeDerivedPerfectCone_id_mem31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
