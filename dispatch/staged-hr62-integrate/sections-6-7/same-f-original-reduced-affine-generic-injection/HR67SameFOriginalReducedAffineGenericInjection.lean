import HigherReconstruction.HR67SameFFiniteAffineCechCover
import HigherReconstruction.HR67SameFGenericBasicOpenDetection
import HigherReconstruction.HR67SameFGenericGlobalInjective
import HigherReconstruction.HR67SameFGenericPointDominates

/-! The actual fraction-point pullback is injective on the original
regular source. Use the already chosen finite affine atlas, the already
constructed point of the birational open, and reducedness of the actual
chart rings. Neither a new chart atlas nor its generic ring maps are
input. This discharges the injectivity argument of the actual Sections
model; proper-coherent finiteness is distinct. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsDomain R]

theorem nativeSameFGenericFromOriginalReducedAffineCover_appTop_injective
    {V : X.Opens} {W : (Spec R).Opens} (e : (V : Scheme) ≅ (W : Scheme))
    (hW : Dense W.1) (hV : Dense V.1)
    (reduced : ∀ i : Fin (nativeSameFFiniteAffineSize X),
      _root_.IsReduced (nativeSameFFiniteAffineRing X i)) :
    Function.Injective (nativeSameFGenericFromDenseOpenIso e hW).appTop.hom := by
  intro s t h
  let η := nativeSameFGenericFromDenseOpenIso e hW
  change η.appTop.hom s = η.appTop.hom t at h
  let z : NativeSameFGlobalSectionRing X := s - t
  have hz : η.appTop.hom z = 0 := by
    change η.appTop.hom (s - t) = 0
    rw [map_sub, h, sub_self]
  have hOpen : X.basicOpen z = ⊥ :=
    nativeSameFGenericBasicOpen_empty_of_read_zero η
      (nativeSameFGenericFromDenseOpenIso_range_in_open e hW hV) z hz
  refine nativeActualModuleSections_eq_of_restrictions (nativeStructureModule X)
    (nativeSameFFiniteAffineOpen X) ⊤ (fun _ => le_top)
    (le_of_eq (nativeSameFFiniteAffineOpen_iSup X).symm) s t ?_
  intro i
  let A := nativeSameFFiniteAffineRing X i
  letI : _root_.IsReduced A := reduced i
  let U := nativeSameFFiniteAffineOpen X i
  let α := nativeSameFFiniteAffineRangeIso X i
  let j : Spec A ⟶ X := α.hom ≫ U.ι
  apply nativeSameFAffineOpenAppTop_detects_actualRestriction U α
  change j.appTop.hom s = j.appTop.hom t
  have hj : (Spec A).basicOpen (j.appTop.hom z) = ⊥ := by
    rw [← Scheme.preimage_basicOpen_top, hOpen]
    rfl
  let γ : NativeSameFGlobalSectionRing (Spec A) ≃+* A :=
    (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv
  have hCoord : PrimeSpectrum.basicOpen (γ (j.appTop.hom z)) = ⊥ :=
    (AlgebraicGeometry.basicOpen_eq_of_affine' (j.appTop.hom z)).symm.trans hj
  have hZero : γ (j.appTop.hom z) = 0 :=
    ((PrimeSpectrum.basicOpen_eq_bot_iff _).mp hCoord).eq_zero
  have hRead : j.appTop.hom z = 0 := γ.injective (hZero.trans (map_zero γ).symm)
  exact sub_eq_zero.mp (by simpa only [z, map_sub] using hRead)

#print axioms nativeSameFGenericFromOriginalReducedAffineCover_appTop_injective
end HigherReconstruction.D5ActualAffine
end
