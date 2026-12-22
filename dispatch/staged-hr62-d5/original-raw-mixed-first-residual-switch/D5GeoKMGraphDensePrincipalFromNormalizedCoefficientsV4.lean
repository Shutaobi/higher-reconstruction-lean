import D5GeoKMLocalizedActualGraphCut

/-! Exact affine graph dense open after a *surjective* coefficient
normalization, with no arbitrary section of that normalization. The
inverse comes from the localized normalized coefficient read being
surjective; the fixed graph quotient supplies injection. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.ActualGraphCut

universe u v w z
variable {C : Type u} [CommRing C] {A : Type v} [CommRing A]
variable {R : Type w} [CommRing R] {S : Type z} [CommRing S] [Algebra R S]
variable (c : C →+* A) (m : C →+* R) (f : A →+* S)
variable (d : C) (p : R) [IsLocalization.Away p S]
variable (hp : m d = p) (hf : f.comp c = (algebraMap R S).comp m)

include m p hp hf in
private theorem normalizedDense_image_unit : IsUnit (f.kerLift (cutRead f (c d))) := by
  change IsUnit (f.kerLift (Ideal.Quotient.mk (RingHom.ker f) (c d)))
  rw [RingHom.kerLift_mk]
  have hr : f (c d) = algebraMap R S (m d) := DFunLike.congr_fun hf d
  rw [hr, hp]
  exact IsLocalization.Away.algebraMap_isUnit (S := S) p

private def normalizedDense_read : CutAway f (c d) →+* S :=
  IsLocalization.Away.lift (S := CutAway f (c d)) (g := f.kerLift) (cutRead f (c d))
    (normalizedDense_image_unit c m f d p hp hf)

private theorem normalizedDense_read_mk (x : Cut f) :
    normalizedDense_read c m f d p hp hf (algebraMap (Cut f) (CutAway f (c d)) x) = f.kerLift x :=
  IsLocalization.Away.lift_eq (S := CutAway f (c d)) (g := f.kerLift) (cutRead f (c d))
    (normalizedDense_image_unit c m f d p hp hf) x

private theorem normalizedDense_read_injective : Function.Injective (normalizedDense_read c m f d p hp hf) := by
  refine (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (cutRead f (c d))) (normalizedDense_read c m f d p hp hf)).mpr ?_
  intro x y
  constructor
  · exact congrArg (normalizedDense_read c m f d p hp hf)
  · intro he
    rw [normalizedDense_read_mk, normalizedDense_read_mk] at he
    exact congrArg (algebraMap (Cut f) (CutAway f (c d))) (RingHom.kerLift_injective f he)

include p hp in
private theorem normalizedDense_source_localizes : IsLocalization ((Submonoid.powers d).map m) S := by
  rw [Submonoid.map_powers, hp]
  exact (inferInstance : IsLocalization.Away p S)

private def normalizedDense_surjective_leg : Localization.Away d →+* S := by
  letI : IsLocalization ((Submonoid.powers d).map m) S :=
    normalizedDense_source_localizes (S := S) m d p hp
  exact IsLocalization.map S m (Submonoid.powers d).le_comap_map

private theorem normalizedDense_surjective_leg_read (x : C) :
    normalizedDense_surjective_leg (S := S) m d p hp (algebraMap C (Localization.Away d) x) = algebraMap R S (m x) := by
  letI : IsLocalization ((Submonoid.powers d).map m) S :=
    normalizedDense_source_localizes (S := S) m d p hp
  unfold normalizedDense_surjective_leg
  apply IsLocalization.map_eq

private theorem normalizedDense_surjective_leg_surjective (hm : Function.Surjective m) :
    Function.Surjective (normalizedDense_surjective_leg (S := S) m d p hp) := by
  letI : IsLocalization ((Submonoid.powers d).map m) S :=
    normalizedDense_source_localizes (S := S) m d p hp
  exact IsLocalization.map_surjective_of_surjective (Submonoid.powers d) (Localization.Away d) S hm

private def normalizedDense_coeff_lift : Localization.Away d →+* CutAway f (c d) :=
  IsLocalization.Away.lift (S := Localization.Away d)
    (g := (algebraMap (Cut f) (CutAway f (c d))).comp ((cutRead f).comp c)) d
    (IsLocalization.Away.algebraMap_isUnit (S := CutAway f (c d)) (cutRead f (c d)))

private theorem normalizedDense_coeff_lift_read (x : C) :
    normalizedDense_coeff_lift c f d (algebraMap C (Localization.Away d) x) =
      algebraMap (Cut f) (CutAway f (c d)) (cutRead f (c x)) :=
  IsLocalization.Away.lift_eq (S := Localization.Away d)
    (g := (algebraMap (Cut f) (CutAway f (c d))).comp ((cutRead f).comp c)) d _ x

private theorem normalizedDense_read_comp :
    (normalizedDense_read c m f d p hp hf).comp (normalizedDense_coeff_lift c f d) =
      normalizedDense_surjective_leg (S := S) m d p hp := by
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  apply RingHom.ext
  intro x
  change normalizedDense_read c m f d p hp hf (normalizedDense_coeff_lift c f d (algebraMap C (Localization.Away d) x)) =
    normalizedDense_surjective_leg (S := S) m d p hp (algebraMap C (Localization.Away d) x)
  rw [normalizedDense_coeff_lift_read, normalizedDense_read_mk, cutRead, RingHom.kerLift_mk, normalizedDense_surjective_leg_read]
  exact DFunLike.congr_fun hf x

def normalizedDensePrincipalEquiv (hm : Function.Surjective m) : CutAway f (c d) ≃+* S :=
  RingEquiv.ofBijective (normalizedDense_read c m f d p hp hf) ⟨normalizedDense_read_injective c m f d p hp hf, by
    intro y
    obtain ⟨x, hx⟩ := normalizedDense_surjective_leg_surjective (S := S) m d p hp hm y
    have h := DFunLike.congr_fun (normalizedDense_read_comp c m f d p hp hf) x
    exact ⟨normalizedDense_coeff_lift c f d x, h.trans hx⟩⟩

theorem normalizedDensePrincipalEquiv_read (hm : Function.Surjective m) (x : A) :
    normalizedDensePrincipalEquiv c m f d p hp hf hm
      (algebraMap (Cut f) (CutAway f (c d)) (cutRead f x)) = f x := by
  change normalizedDense_read c m f d p hp hf
    (algebraMap (Cut f) (CutAway f (c d)) (cutRead f x)) = f x
  rw [normalizedDense_read_mk, cutRead, RingHom.kerLift_mk]

#print axioms normalizedDensePrincipalEquiv
#print axioms normalizedDensePrincipalEquiv_read

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.ActualGraphCut
