import D5GeoKMW4NativeTensorRing
import Mathlib.AlgebraicGeometry.Scheme

/-!
The actual native W4 affine presentation and the two original arrows on its
structure-sheaf sections.  This is Γ on the top open of this particular Spec,
not Γ of the full original completed resolution.  The native open immersion
into that resolution and its finite cover remain a separate geometry step.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization

open W4Universal AlgebraicGeometry CategoryTheory
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance w4SectionsPivotRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)
local instance w4SectionsUniversalOldAlgebra : Algebra (OldVChart K) (E4 K) :=
  (w4UniversalOldToPivot K).toAlgebra
local instance w4SectionsVChartOldAlgebra : Algebra (OldVChart K) (VChart c i) :=
  (w4OldNative c i).toAlgebra
local instance w4SectionsPivotOldAlgebra : Algebra (OldVChart K) (FourthPivot c i) :=
  ((fourthPivotScalar c i).comp (w4OldNative c i)).toAlgebra
local instance w4SectionsNativeTensorRing : CommRing (w4NativeTensor c i) :=
  Algebra.TensorProduct.instCommRing

abbrev w4NativeAffine : Scheme.{u} := Spec (CommRingCat.of (FourthPivot c i))

/-- Contravariant map to the actual universal closed affine chart. -/
def w4NativeToUniversalAffine : w4NativeAffine c i ⟶ Spec (CommRingCat.of (E4 K)) :=
  Spec.map (CommRingCat.ofHom (w4PivotNative c i))

/-- Contravariant map to the same marked native old v-chart. -/
def w4NativeToOldAffine : w4NativeAffine c i ⟶ Spec (CommRingCat.of (VChart c i)) :=
  Spec.map (CommRingCat.ofHom (fourthPivotScalar c i))

/-- The two native affine projections have the original common base. -/
theorem w4NativeAffine_common_old_base :
    w4NativeToUniversalAffine c i ≫ Spec.map (CommRingCat.ofHom (w4UniversalOldToPivot K)) =
      w4NativeToOldAffine c i ≫ Spec.map (CommRingCat.ofHom (w4OldNative c i)) := by
  unfold w4NativeToUniversalAffine w4NativeToOldAffine
  simp only [← Spec.map_comp]
  exact congrArg
    (fun f : OldVChart K →+* FourthPivot c i => Spec.map (CommRingCat.ofHom f))
    (w4Native_old_square c i).symm

private def w4NativeTensorRead :
    CommRingCat.of (FourthPivot c i) ≅ CommRingCat.of (w4NativeTensor c i) :=
  (w4NativeTensorEquiv c i).symm.toRingEquiv.toCommRingCatIso

/-- The actual affine W4 structure-sheaf sections in tensor coordinates. -/
def w4NativeAffineSections :
    Γ(w4NativeAffine c i, ⊤) ≅ CommRingCat.of (w4NativeTensor c i) :=
  Scheme.ΓSpecIso (CommRingCat.of (FourthPivot c i)) ≪≫ w4NativeTensorRead c i

private theorem spec_appTop_with_ring_read {R S T : CommRingCat.{u}}
    (f : R ⟶ S) (e : S ≅ T) (g : R ⟶ T) (h : f ≫ e.hom = g) :
    (Spec.map f).appTop ≫ (Scheme.ΓSpecIso S ≪≫ e).hom = (Scheme.ΓSpecIso R).hom ≫ g := by
  rw [Iso.trans_hom, ← Category.assoc, Scheme.ΓSpecIso_naturality, Category.assoc, h]

/-- Pulling back universal W4 sections is the original left tensor leg. -/
theorem w4NativeAffineSections_universal :
    (w4NativeToUniversalAffine c i).appTop ≫ (w4NativeAffineSections c i).hom =
      (Scheme.ΓSpecIso (CommRingCat.of (E4 K))).hom ≫
        CommRingCat.ofHom (w4NativeTensorLeft c i).toRingHom := by
  apply spec_appTop_with_ring_read
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change (w4NativeTensorEquiv c i).symm (w4PivotNative c i a) = w4NativeTensorLeft c i a
  rw [← w4NativeTensorEquiv_original_universal c i a, AlgEquiv.symm_apply_apply]

/-- Pulling back an old native section is the original right tensor leg. -/
theorem w4NativeAffineSections_old :
    (w4NativeToOldAffine c i).appTop ≫ (w4NativeAffineSections c i).hom =
      (Scheme.ΓSpecIso (CommRingCat.of (VChart c i))).hom ≫
        CommRingCat.ofHom (w4NativeTensorRight c i).toRingHom := by
  apply spec_appTop_with_ring_read
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change (w4NativeTensorEquiv c i).symm (fourthPivotScalar c i a) = w4NativeTensorRight c i a
  rw [← w4NativeTensorEquiv_original_old c i a, AlgEquiv.symm_apply_apply]

#print axioms w4NativeAffine_common_old_base
#print axioms w4NativeAffineSections
#print axioms w4NativeAffineSections_universal
#print axioms w4NativeAffineSections_old

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
end
