import D5GeoKMOriginalNativeMixedCompletedSixthReadAtoms

/-! The actual old sixth projection, after completion, is the native
ordered sixth mixed projection followed by the native reciprocal.
Compare the two whole homomorphisms using the old U surface/ratio
presentation and then the genuine marked Pu localization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
open HROriginalWireBase WireSideBaseChange
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

omit [CharZero K] in
private theorem originalMixedOldU_hom_ext {A : Type u} [CommRing A]
    (f g : OldUChart K →+* A)
    (hwire : ∀ a : HROriginalWireBase.Surface K,
      f (originalOldUSurfaceArrow (K := K) a) = g (originalOldUSurfaceArrow (K := K) a))
    (hratio : f (oldUCoeff K (oldUV K)) = g (oldUCoeff K (oldUV K))) :
    f = g := by
  let e : OldUChart K ≃+* Chart (originalUWireSide K) := originalOldUOneVarEquiv (K := K)
  have h : f.comp e.symm.toRingHom = g.comp e.symm.toRingHom := by
    apply side_hom_ext (originalUWireSide K)
    · intro a
      change f (e.symm (sideBase (originalUWireSide K) a)) = g (e.symm (sideBase (originalUWireSide K) a))
      have he : e (originalOldUSurfaceArrow (K := K) a) = sideBase (originalUWireSide K) a :=
        originalOldUOneVarEquiv_surface a
      rw [← he, RingEquiv.symm_apply_apply]
      exact hwire a
    · change f (e.symm (coord (originalUWireSide K))) = g (e.symm (coord (originalUWireSide K)))
      have he : e (oldUCoeff K (oldUV K)) = coord (originalUWireSide K) := originalOldUOneVarEquiv_ratio
      rw [← he, RingEquiv.symm_apply_apply]
      exact hratio
  apply RingHom.ext
  intro a
  have ha : f (e.symm (e a)) = g (e.symm (e a)) := DFunLike.congr_fun h (e a)
  rwa [RingEquiv.symm_apply_apply] at ha

theorem originalMixedSixthCompleted_projection_comparison :
    originalMixedNativeReadViaSixth c i = originalMixedNativeReadViaCompletedSixth c i := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (oldUCoeff K (oldUPu K)))
  apply originalMixedOldU_hom_ext
  · intro a
    exact originalMixedSixthBothReads_surface c i a
  · exact originalMixedSixthBothReads_ratio c i

#print axioms originalMixedSixthCompleted_projection_comparison
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
