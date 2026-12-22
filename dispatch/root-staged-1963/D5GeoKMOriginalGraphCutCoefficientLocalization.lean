import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic

/-! If a specified affine graph evaluation into R[p⁻¹] reads every
coefficient of R by its original localization map, its scheme-theoretic
kernel cut restricted to that very p-open is R[p⁻¹]. This is before any
base change, not a claim that a new graph kernel commutes with pullback. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalGraphCutCoefficient

universe u v w
variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] {S : Type w} [CommRing S]
variable (c : R →+* A) (f : A →+* S) (p : R)

abbrev Cut := A ⧸ RingHom.ker f

def cutCoeff : R →+* Cut f := (Ideal.Quotient.mk (RingHom.ker f)).comp c

abbrev CoeffAway := Localization.Away (cutCoeff c f p)

def ambientAwayRead : A →+* CoeffAway c f p :=
  (algebraMap (Cut f) (CoeffAway c f p)).comp (Ideal.Quotient.mk (RingHom.ker f))

variable [Algebra R S] [IsLocalization.Away p S]
variable (h : f.comp c = algebraMap R S)

include h in
private theorem cutCoeff_image_unit : IsUnit (f.kerLift (cutCoeff c f p)) := by
  change IsUnit (f.kerLift (Ideal.Quotient.mk (RingHom.ker f) (c p)))
  rw [RingHom.kerLift_mk]
  have hh : f (c p) = algebraMap R S p := DFunLike.congr_fun h p
  rw [hh]
  exact IsLocalization.Away.algebraMap_isUnit (S := S) p

private def coeffAwayDenseRead : CoeffAway c f p →+* S :=
  IsLocalization.Away.lift (S := CoeffAway c f p) (g := f.kerLift)
    (cutCoeff c f p) (cutCoeff_image_unit c f p h)

private theorem coeffAwayDenseRead_base (x : Cut f) :
    coeffAwayDenseRead c f p h (algebraMap (Cut f) (CoeffAway c f p) x) = f.kerLift x :=
  IsLocalization.Away.lift_eq (S := CoeffAway c f p) (g := f.kerLift)
    (cutCoeff c f p) (cutCoeff_image_unit c f p h) x

private theorem coeffAwayDenseRead_injective :
    Function.Injective (coeffAwayDenseRead c f p h) := by
  refine (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (cutCoeff c f p)) (coeffAwayDenseRead c f p h)).mpr ?_
  intro x y
  constructor
  · exact congrArg (coeffAwayDenseRead c f p h)
  · intro he
    rw [coeffAwayDenseRead_base, coeffAwayDenseRead_base] at he
    exact congrArg (algebraMap (Cut f) (CoeffAway c f p)) (RingHom.kerLift_injective f he)

omit [Algebra R S] [IsLocalization.Away p S] in
private theorem sectionDenominator_unit :
    IsUnit (((algebraMap (Cut f) (CoeffAway c f p)).comp (cutCoeff c f)) p) :=
  IsLocalization.Away.algebraMap_isUnit (S := CoeffAway c f p) (cutCoeff c f p)

private def coeffAwaySection : S →+* CoeffAway c f p :=
  IsLocalization.Away.lift (S := S)
    (g := (algebraMap (Cut f) (CoeffAway c f p)).comp (cutCoeff c f)) p
    (sectionDenominator_unit c f p)

private theorem coeffAwaySection_read (a : R) :
    coeffAwaySection c f p (algebraMap R S a) =
      algebraMap (Cut f) (CoeffAway c f p) (cutCoeff c f a) :=
  IsLocalization.Away.lift_eq (S := S)
    (g := (algebraMap (Cut f) (CoeffAway c f p)).comp (cutCoeff c f)) p
    (sectionDenominator_unit c f p) a

private theorem coeffAwayDenseRead_section :
    (coeffAwayDenseRead c f p h).comp (coeffAwaySection c f p) = RingHom.id S := by
  apply IsLocalization.ringHom_ext (Submonoid.powers p)
  apply RingHom.ext
  intro a
  change coeffAwayDenseRead c f p h (coeffAwaySection c f p (algebraMap R S a)) =
    algebraMap R S a
  rw [coeffAwaySection_read, coeffAwayDenseRead_base, cutCoeff, RingHom.comp_apply, RingHom.kerLift_mk]
  exact DFunLike.congr_fun h a

def coefficientLocalizationEquiv : CoeffAway c f p ≃+* S :=
  RingEquiv.ofBijective (coeffAwayDenseRead c f p h)
    ⟨coeffAwayDenseRead_injective c f p h,
      fun x => ⟨coeffAwaySection c f p x, DFunLike.congr_fun (coeffAwayDenseRead_section c f p h) x⟩⟩

theorem coefficientLocalizationEquiv_reads_ambient (a : A) :
    coefficientLocalizationEquiv c f p h (ambientAwayRead c f p a) = f a := by
  change coeffAwayDenseRead c f p h
    (algebraMap (Cut f) (CoeffAway c f p) (Ideal.Quotient.mk (RingHom.ker f) a)) = f a
  rw [coeffAwayDenseRead_base, RingHom.kerLift_mk]

#print axioms coefficientLocalizationEquiv
#print axioms coefficientLocalizationEquiv_reads_ambient

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalGraphCutCoefficient
