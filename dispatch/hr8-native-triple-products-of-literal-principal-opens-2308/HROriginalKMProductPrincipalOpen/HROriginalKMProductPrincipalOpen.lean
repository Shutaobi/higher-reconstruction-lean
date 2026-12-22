import HROriginalKMPrincipalRingScheme
import HROriginalKMOpenIntersection

/-! The intersection of two specified principal opens in one affine
chart is the Spec of the localization at their product. The ring
arrows preserve the actual old chart generators and identify the
native pullback; no Γ–Spec adjunction is used. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMProductPrincipalOpen

open HROriginalKMPrincipalRingScheme
universe u
variable {R : Type u} [CommRing R] (d e : R)

private theorem first_unit_in_product :
    IsUnit (algebraMap R (Localization.Away (d * e)) d) := by
  apply (PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit (f := d * e) (g := d)).mp
  rw [PrimeSpectrum.basicOpen_mul]
  exact inf_le_left

private theorem second_unit_in_product :
    IsUnit (algebraMap R (Localization.Away (d * e)) e) := by
  apply (PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit (f := d * e) (g := e)).mp
  rw [PrimeSpectrum.basicOpen_mul]
  exact inf_le_right

def leftToProduct : Localization.Away d →+* Localization.Away (d * e) :=
  IsLocalization.Away.lift (S := Localization.Away d) (g := algebraMap R (Localization.Away (d * e)))
    d (first_unit_in_product d e)

def rightToProduct : Localization.Away e →+* Localization.Away (d * e) :=
  IsLocalization.Away.lift (S := Localization.Away e) (g := algebraMap R (Localization.Away (d * e)))
    e (second_unit_in_product d e)

theorem leftToProduct_read (x : R) :
    leftToProduct d e (algebraMap R (Localization.Away d) x) = algebraMap R (Localization.Away (d * e)) x :=
  IsLocalization.Away.lift_eq (S := Localization.Away d) (g := algebraMap R (Localization.Away (d * e)))
    d (first_unit_in_product d e) x

theorem rightToProduct_read (x : R) :
    rightToProduct d e (algebraMap R (Localization.Away e) x) = algebraMap R (Localization.Away (d * e)) x :=
  IsLocalization.Away.lift_eq (S := Localization.Away e) (g := algebraMap R (Localization.Away (d * e)))
    e (second_unit_in_product d e) x

variable {A B : Type u} [CommRing A] [CommRing B]
variable (p : R →+* A) (q : R →+* B)
variable (ea : Localization.Away d ≃+* A) (eb : Localization.Away e ≃+* B)
variable (ha : ea.toRingHom.comp (algebraMap R (Localization.Away d)) = p)
variable (hb : eb.toRingHom.comp (algebraMap R (Localization.Away e)) = q)

def namedLeftToProduct : A →+* Localization.Away (d * e) :=
  (leftToProduct d e).comp ea.symm.toRingHom

def namedRightToProduct : B →+* Localization.Away (d * e) :=
  (rightToProduct d e).comp eb.symm.toRingHom

include ha in
theorem namedLeftToProduct_reads :
    (namedLeftToProduct d e ea).comp p = algebraMap R (Localization.Away (d * e)) := by
  apply RingHom.ext
  intro x
  have h : ea (algebraMap R (Localization.Away d) x) = p x := DFunLike.congr_fun ha x
  change leftToProduct d e (ea.symm (p x)) = _
  rw [← h, RingEquiv.symm_apply_apply, leftToProduct_read]

include hb in
theorem namedRightToProduct_reads :
    (namedRightToProduct d e eb).comp q = algebraMap R (Localization.Away (d * e)) := by
  apply RingHom.ext
  intro x
  have h : eb (algebraMap R (Localization.Away e) x) = q x := DFunLike.congr_fun hb x
  change rightToProduct d e (eb.symm (q x)) = _
  rw [← h, RingEquiv.symm_apply_apply, rightToProduct_read]

include ha hb in
theorem productPrincipal_isPullback :
    IsPullback (exactSpecMap (namedLeftToProduct d e ea)) (exactSpecMap (namedRightToProduct d e eb))
      (exactSpecMap p) (exactSpecMap q) := by
  letI := exactSpec_principalOpen p d ea ha
  letI := exactSpec_principalOpen q e eb hb
  have hl : exactSpecMap (namedLeftToProduct d e ea) ≫ exactSpecMap p = exactPrincipalSpec (d * e) := by
    simp only [exactSpecMap, exactPrincipalSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      namedLeftToProduct_reads d e p ea ha]
  have hr : exactSpecMap (namedRightToProduct d e eb) ≫ exactSpecMap q = exactPrincipalSpec (d * e) := by
    simp only [exactSpecMap, exactPrincipalSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      namedRightToProduct_reads d e q eb hb]
  letI : IsOpenImmersion (exactSpecMap (namedLeftToProduct d e ea) ≫ exactSpecMap p) := by
    rw [hl]
    exact exactPrincipalSpec_open (d * e)
  refine Scheme.HROriginalKMOpenIntersection.isPullback_of_actual_range _ _ _ _ (hl.trans hr.symm) ?_
  apply TopologicalSpace.Opens.ext
  change Set.range (exactSpecMap (namedLeftToProduct d e ea) ≫ exactSpecMap p).base =
    Set.range (exactSpecMap p).base ∩ Set.range (exactSpecMap q).base
  rw [hl, exactPrincipalSpec_range, exactSpec_principalRange p d ea ha, exactSpec_principalRange q e eb hb,
    PrimeSpectrum.basicOpen_mul]
  rfl

#print axioms namedLeftToProduct_reads
#print axioms namedRightToProduct_reads
#print axioms productPrincipal_isPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMProductPrincipalOpen
