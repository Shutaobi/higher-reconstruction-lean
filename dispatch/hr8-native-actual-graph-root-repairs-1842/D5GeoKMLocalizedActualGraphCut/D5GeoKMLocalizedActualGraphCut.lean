import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic

/-! Exact localization of the affine kernel cut of a specified ring
map. The map to the same dense ring is fixed before the localization.
This is used for original arbitrary-frame/pivot intersections; it
does not assert that a new graph kernel may be computed after a
non-flat base change. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.ActualGraphCut
universe u v

variable {A : Type u} [CommRing A] {S : Type v} [CommRing S]
variable (f : A →+* S) (d : A)

abbrev Cut := A ⧸ RingHom.ker f

def cutRead : A →+* Cut f := Ideal.Quotient.mk (RingHom.ker f)

abbrev CutAway := Localization.Away (cutRead f d)

private theorem cutAway_isLocalization :
    IsLocalization ((Submonoid.powers d).map (cutRead f)) (CutAway f d) := by
  rw [Submonoid.map_powers]
  exact (inferInstance : IsLocalization.Away (cutRead f d) (CutAway f d))

def localizationCutMap : Localization.Away d →+* CutAway f d := by
  letI := cutAway_isLocalization f d
  exact IsLocalization.map (CutAway f d) (cutRead f) (Submonoid.powers d).le_comap_map

theorem localizationCutMap_read (a : A) :
    localizationCutMap f d (algebraMap A (Localization.Away d) a) =
      algebraMap (Cut f) (CutAway f d) (cutRead f a) := by
  letI := cutAway_isLocalization f d
  unfold localizationCutMap
  apply IsLocalization.map_eq

theorem localizationCutMap_surjective : Function.Surjective (localizationCutMap f d) := by
  letI := cutAway_isLocalization f d
  have h : Function.Surjective (cutRead f) := Ideal.Quotient.mk_surjective
  exact IsLocalization.map_surjective_of_surjective (Submonoid.powers d)
    (Localization.Away d) (CutAway f d) h

variable (g : Localization.Away d →+* S)
variable (hg : g.comp (algebraMap A (Localization.Away d)) = f)

include hg in
private theorem cutImageDenominator_isUnit : IsUnit (f.kerLift (cutRead f d)) := by
  have h := DFunLike.congr_fun hg d
  change g (algebraMap A (Localization.Away d) d) = f d at h
  rw [cutRead, RingHom.kerLift_mk, ← h]
  exact IsUnit.map g (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d)

private def cutDenseRead : CutAway f d →+* S :=
  IsLocalization.Away.lift (S := CutAway f d) (g := f.kerLift) (cutRead f d)
    (cutImageDenominator_isUnit f d g hg)

private theorem cutDenseRead_base (x : Cut f) :
    cutDenseRead f d g hg (algebraMap (Cut f) (CutAway f d) x) = f.kerLift x :=
  IsLocalization.Away.lift_eq (S := CutAway f d) (g := f.kerLift) (cutRead f d)
    (cutImageDenominator_isUnit f d g hg) x

private theorem cutDenseRead_injective : Function.Injective (cutDenseRead f d g hg) := by
  refine (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (cutRead f d)) (cutDenseRead f d g hg)).mpr ?_
  intro x y
  constructor
  · exact congrArg (cutDenseRead f d g hg)
  · intro h
    rw [cutDenseRead_base, cutDenseRead_base] at h
    exact congrArg (algebraMap (Cut f) (CutAway f d)) (RingHom.kerLift_injective f h)

theorem localized_cut_factorization : (cutDenseRead f d g hg).comp (localizationCutMap f d) = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  apply RingHom.ext
  intro a
  change cutDenseRead f d g hg (localizationCutMap f d (algebraMap A (Localization.Away d) a)) =
    g (algebraMap A (Localization.Away d) a)
  rw [localizationCutMap_read, cutDenseRead_base, cutRead, RingHom.kerLift_mk]
  exact (DFunLike.congr_fun hg a).symm

include hg in
theorem localized_cut_kernel :
    RingHom.ker g = RingHom.ker (localizationCutMap f d) := by
  rw [← localized_cut_factorization f d g hg,
    RingHom.ker_comp_of_injective _ (cutDenseRead_injective f d g hg)]

def localAffineCutEquiv :
    Localization.Away d ⧸ RingHom.ker g ≃+* CutAway f d :=
  (Ideal.quotEquivOfEq (localized_cut_kernel f d g hg)).trans
    ((localizationCutMap f d).quotientKerEquivOfSurjective (localizationCutMap_surjective f d))

theorem localAffineCutEquiv_mk (a : Localization.Away d) :
    localAffineCutEquiv f d g hg (Ideal.Quotient.mk (RingHom.ker g) a) =
      localizationCutMap f d a := by
  rw [localAffineCutEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

theorem localAffineCutEquiv_original (a : A) :
    localAffineCutEquiv f d g hg (Ideal.Quotient.mk (RingHom.ker g)
      (algebraMap A (Localization.Away d) a)) = algebraMap (Cut f) (CutAway f d) (cutRead f a) := by
  rw [localAffineCutEquiv_mk, localizationCutMap_read]

/-- Transport between two specified affine kernel cuts using a
genuine ambient isomorphism and the equality of their dense reads. -/
private theorem ringEquiv_kernel_map {R : Type*} [CommRing R]
    (F G : R →+* S) (e : R ≃+* R) (he : G.comp e.toRingHom = F) :
    RingHom.ker G = Ideal.map e.toRingHom (RingHom.ker F) := by
  have h : Ideal.comap e.toRingHom (RingHom.ker G) = RingHom.ker F := by
    rw [RingHom.comap_ker, he]
  calc
    _ = Ideal.map e.toRingHom (Ideal.comap e.toRingHom (RingHom.ker G)) :=
      (Ideal.map_comap_of_surjective e.toRingHom e.surjective (RingHom.ker G)).symm
    _ = _ := congrArg (Ideal.map e.toRingHom) h

def transportAffineCut {R : Type*} [CommRing R]
    (F G : R →+* S) (e : R ≃+* R) (he : G.comp e.toRingHom = F) :
    R ⧸ RingHom.ker F ≃+* R ⧸ RingHom.ker G :=
  Ideal.quotientEquiv (RingHom.ker F) (RingHom.ker G) e (ringEquiv_kernel_map F G e he)

theorem transportAffineCut_mk {R : Type*} [CommRing R]
    (F G : R →+* S) (e : R ≃+* R) (he : G.comp e.toRingHom = F) (a : R) :
    transportAffineCut F G e he (Ideal.Quotient.mk (RingHom.ker F) a) =
      Ideal.Quotient.mk (RingHom.ker G) (e a) :=
  Ideal.quotientEquiv_mk _ _ _ _ a

#print axioms localizationCutMap_read
#print axioms localizationCutMap_surjective
#print axioms localized_cut_factorization
#print axioms localized_cut_kernel
#print axioms localAffineCutEquiv_original
#print axioms transportAffineCut_mk

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.ActualGraphCut
