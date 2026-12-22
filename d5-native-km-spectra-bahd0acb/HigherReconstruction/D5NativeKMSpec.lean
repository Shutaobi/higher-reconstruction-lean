import D5GeoKMOverlap
import HigherReconstruction.D5NativeBaseChartScalars

/-! The two exact first-factor chart spectra over the original completed D₅ base.
This does not identify their maps into the global resolution or choose a tilting side. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
universe u
variable {K : Type u} [Field K]

abbrev chartRing (c : K) (d : Side (Local.BaseRing c)) : CommRingCat.{u} :=
  CommRingCat.of (Chart d)

abbrev overlapRing (c : K) (d : Side (Local.BaseRing c)) : CommRingCat.{u} :=
  CommRingCat.of (Overlap d)

def chartCoeff (c : K) (d : Side (Local.BaseRing c)) :
    completedBaseRingObj c ⟶ chartRing c d :=
  CommRingCat.ofHom ((Ideal.Quotient.mk (relations d)).comp Polynomial.C)

def toOverlap (c : K) (d : Side (Local.BaseRing c)) : chartRing c d ⟶ overlapRing c d :=
  CommRingCat.ofHom (algebraMap (Chart d) (Overlap d))

def overlapCoeff (c : K) (d : Side (Local.BaseRing c)) :
    completedBaseRingObj c ⟶ overlapRing c d :=
  chartCoeff c d ≫ toOverlap c d

def chartStructure (c : K) (d : Side (Local.BaseRing c)) :
    Spec (chartRing c d) ⟶ completedBaseScheme c :=
  Spec.map (chartCoeff c d)

def overlapStructure (c : K) (d : Side (Local.BaseRing c)) :
    Spec (overlapRing c d) ⟶ completedBaseScheme c :=
  Spec.map (overlapCoeff c d)

def overlapToChart (c : K) (d : Side (Local.BaseRing c)) :
    Spec (overlapRing c d) ⟶ Spec (chartRing c d) :=
  Spec.map (toOverlap c d)

def actualOverlapRingIso (c : K) (i : {k : K // k^2 = -1}) :
    overlapRing c (actual c i) ≅ overlapRing c (actual c i).rev :=
  (actualOverlap c i).toCommRingCatIso

private theorem exact_overlap_coeff_iso (c : K) (i : {k : K // k^2 = -1}) :
    overlapCoeff c (actual c i) ≫ (actualOverlapRingIso c i).hom =
      overlapCoeff c (actual c i).rev := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change actualOverlap c i (coeff (actual c i) r) = coeff (actual c i).rev r
  exact actualOverlap_coeff c i r

def actualOverlapSpecIso (c : K) (i : {k : K // k^2 = -1}) :
    Spec (overlapRing c (actual c i).rev) ≅ Spec (overlapRing c (actual c i)) where
  hom := Spec.map (actualOverlapRingIso c i).hom
  inv := Spec.map (actualOverlapRingIso c i).inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

theorem actual_chart_squares (c : K) (i : {k : K // k^2 = -1}) :
    (overlapToChart c (actual c i) ≫ chartStructure c (actual c i) =
      overlapStructure c (actual c i)) ∧
    (overlapToChart c (actual c i).rev ≫ chartStructure c (actual c i).rev =
      overlapStructure c (actual c i).rev) :=
  ⟨(Spec.map_comp (chartCoeff c (actual c i)) (toOverlap c (actual c i))).symm,
    (Spec.map_comp (chartCoeff c (actual c i).rev) (toOverlap c (actual c i).rev)).symm⟩

theorem actual_reciprocal_over_base (c : K) (i : {k : K // k^2 = -1}) :
    (actualOverlapSpecIso c i).hom ≫ overlapStructure c (actual c i) =
      overlapStructure c (actual c i).rev := by
  change Spec.map (actualOverlapRingIso c i).hom ≫ Spec.map (overlapCoeff c (actual c i)) =
    Spec.map (overlapCoeff c (actual c i).rev)
  rw [← Spec.map_comp, exact_overlap_coeff_iso]

theorem actual_reciprocal_appTop (c : K) (i : {k : K // k^2 = -1}) :
    (actualOverlapSpecIso c i).hom.appTop ≫ (Scheme.ΓSpecIso (overlapRing c (actual c i).rev)).hom =
      (Scheme.ΓSpecIso (overlapRing c (actual c i))).hom ≫ (actualOverlapRingIso c i).hom :=
  Scheme.ΓSpecIso_naturality (actualOverlapRingIso c i).hom

private theorem scalar_on_spec (c : K) {B : CommRingCat.{u}}
    (f : completedBaseRingObj c ⟶ B) :
    chartScalar c (Spec.map f) ⊤ le_rfl = f ≫ (Scheme.ΓSpecIso B).inv := by
  simpa only [chartScalar, Scheme.Hom.appLE_eq_app] using
    (Scheme.ΓSpecIso_inv_naturality f).symm

def chartNativeScalar (c : K) (d : Side (Local.BaseRing c)) :
    completedBaseRingObj c ⟶ (Spec (chartRing c d)).presheaf.obj (op ⊤) :=
  chartScalar c (chartStructure c d) ⊤ le_rfl

def overlapNativeScalar (c : K) (d : Side (Local.BaseRing c)) :
    completedBaseRingObj c ⟶ (Spec (overlapRing c d)).presheaf.obj (op ⊤) :=
  chartScalar c (overlapStructure c d) ⊤ le_rfl

theorem actual_native_overlap_scalar (c : K) (i : {k : K // k^2 = -1}) :
    overlapNativeScalar c (actual c i) =
      overlapCoeff c (actual c i) ≫ (Scheme.ΓSpecIso (overlapRing c (actual c i))).inv :=
  scalar_on_spec c (overlapCoeff c (actual c i))

private theorem native_localization (c : K) (d : Side (Local.BaseRing c)) :
    chartNativeScalar c d ≫ (overlapToChart c d).appTop = overlapNativeScalar c d := by
  change chartScalar c (Spec.map (chartCoeff c d)) ⊤ le_rfl ≫ (Spec.map (toOverlap c d)).appTop =
    chartScalar c (Spec.map (overlapCoeff c d)) ⊤ le_rfl
  rw [scalar_on_spec c (chartCoeff c d), scalar_on_spec c (overlapCoeff c d),
    Category.assoc, ← Scheme.ΓSpecIso_inv_naturality (toOverlap c d), ← Category.assoc]
  rfl

theorem actual_native_localization_pair (c : K) (i : {k : K // k^2 = -1}) :
    (chartNativeScalar c (actual c i) ≫ (overlapToChart c (actual c i)).appTop =
      overlapNativeScalar c (actual c i)) ∧
    (chartNativeScalar c (actual c i).rev ≫ (overlapToChart c (actual c i).rev).appTop =
      overlapNativeScalar c (actual c i).rev) :=
  ⟨native_localization c (actual c i), native_localization c (actual c i).rev⟩

theorem actual_native_reciprocal (c : K) (i : {k : K // k^2 = -1}) :
    overlapNativeScalar c (actual c i) ≫ (actualOverlapSpecIso c i).hom.appTop =
      overlapNativeScalar c (actual c i).rev := by
  change chartScalar c (Spec.map (overlapCoeff c (actual c i))) ⊤ le_rfl ≫
      (Spec.map (actualOverlapRingIso c i).hom).appTop =
    chartScalar c (Spec.map (overlapCoeff c (actual c i).rev)) ⊤ le_rfl
  rw [scalar_on_spec c (overlapCoeff c (actual c i)), scalar_on_spec c (overlapCoeff c (actual c i).rev),
    Category.assoc, ← Scheme.ΓSpecIso_inv_naturality (actualOverlapRingIso c i).hom, ← Category.assoc,
    exact_overlap_coeff_iso]

#print axioms actual_chart_squares
#print axioms actual_reciprocal_over_base
#print axioms actual_reciprocal_appTop
#print axioms actual_native_overlap_scalar
#print axioms actual_native_localization_pair
#print axioms actual_native_reciprocal

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
end
