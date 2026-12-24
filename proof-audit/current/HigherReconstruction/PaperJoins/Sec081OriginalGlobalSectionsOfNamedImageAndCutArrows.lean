import D5ActualGlobalEndPush
import HigherReconstruction.PaperJoins.Sec081OriginalTautologicalImageMarkOnStructuralAugmentation

/-! The literal original section module of a named tautological summand and
all its corner arrows, for the structural scalar map already used in q_R.
Neither full faithfulness of global sections nor bijectivity of q_R is assumed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
universe u
set_option autoImplicit false
variable {X : Scheme.{u}} {R : Type u} [CommRing R]

/-- Evaluation of the original image inclusion gives the actual submodule
ran(q_R(e)); the preimage of a section is its original image projection. -/
def originalNamedImageOnGlobalSections81
    (a : R →+* chartRing (⊤ : X.Opens)) {T : X.Modules}
    (e : CategoryTheory.End T) (he : e * e = e) :
    letI := nativeActualGlobalSectionBaseModule a T
    letI := nativeActualGlobalSectionBaseModule a (image e.asHom)
    NativeActualGlobalSections (image e.asHom) ≃ₗ[R]
      LinearMap.range (nativeActualGlobalEndPush a T e) := by
  letI := nativeActualGlobalSectionBaseModule a T
  letI := nativeActualGlobalSectionBaseModule a (image e.asHom)
  let j := nativeActualGlobalSectionBaseMap a (image.ι e.asHom)
  let p := nativeActualGlobalSectionBaseMap a (factorThruImage e.asHom)
  let Q := nativeActualGlobalEndPush a T e
  have left (v : NativeActualGlobalSections (image e.asHom)) : p (j v) = v := by
    change nativeActualGlobalSectionBaseMap a
      (image.ι e.asHom ≫ factorThruImage e.asHom) v = v
    rw [originalTautologicalImageSplit81 e he]
    rfl
  have fac (x : NativeActualGlobalSections T) : j (p x) = Q x := by
    change nativeActualGlobalSectionBaseMap a
      (factorThruImage e.asHom ≫ image.ι e.asHom) x = Q x
    rw [image.fac]
    rfl
  let F := j.codRestrict (LinearMap.range Q) (fun v =>
    ⟨j v, (fac (j v)).symm.trans (congrArg (fun z => j z) (left v))⟩)
  refine LinearEquiv.ofBijective F ⟨?_, ?_⟩
  · intro v w h
    have h' : j v = j w := congrArg Subtype.val h
    exact (left v).symm.trans ((congrArg (fun z => p z) h').trans (left w))
  · intro y
    obtain ⟨w, hw⟩ := y.property
    have h : j (p w) = y.val := (fac w).trans hw
    refine ⟨p y.val, ?_⟩
    apply Subtype.ext
    change j (p y.val) = y.val
    exact ((congrArg (fun z => j (p z)) h.symm).trans
      (congrArg (fun z => j z) (left (p w)))).trans h

/-- For arbitrary e,d (in particular any two of the original six names),
the very same arrow on the actual sheaf summands reads v ↦ q_R(d)(Γf(v)).
There is no chosen section-module action, arrow comparison or commutative
square in the assumptions. -/
theorem originalAllCutArrowsOnGlobalRanges81
    (a : R →+* chartRing (⊤ : X.Opens)) {T V : X.Modules}
    (e : CategoryTheory.End T) (d : CategoryTheory.End V)
    (he : e * e = e) (hd : d * d = d) (f : T ⟶ V)
    (x : NativeActualGlobalSections (image e.asHom)) :
    ((originalNamedImageOnGlobalSections81 a d hd
        (nativeActualGlobalSectionBaseMap a
          (image.ι e.asHom ≫ f ≫ factorThruImage d.asHom) x))).val =
      (nativeActualGlobalEndPush a V d)
        (nativeActualGlobalSectionBaseMap a f
          (originalNamedImageOnGlobalSections81 a e he x).val) := by
  change nativeActualGlobalSectionBaseMap a
    ((image.ι e.asHom ≫ f ≫ factorThruImage d.asHom) ≫ image.ι d.asHom) x =
    nativeActualGlobalSectionBaseMap a (image.ι e.asHom ≫ f ≫ d.asHom) x
  simp only [Category.assoc, image.fac]

#print axioms originalNamedImageOnGlobalSections81
#print axioms originalAllCutArrowsOnGlobalRanges81
end HigherReconstruction.D5ActualAffine
end
