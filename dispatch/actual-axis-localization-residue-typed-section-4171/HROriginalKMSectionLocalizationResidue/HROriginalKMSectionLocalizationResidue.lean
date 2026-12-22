import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! For a genuine ring section A → D with a right inverse, compute
the residue field of the localization of A at the prime ker(A → D),
and its literal coefficient field section. Both maps are built from
the original fraction/localization maps and are proved compatible. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalSectionLocalization
open scoped nonZeroDivisors
universe u v
variable {A : Type u} {D : Type v} [CommRing A] [CommRing D] [IsDomain D]
variable (r : A →+* D)

local instance sectionKernelPrime : (RingHom.ker r).IsPrime := RingHom.ker_isPrime r

abbrev SectionLocal := Localization.AtPrime (RingHom.ker r)

private theorem sectionRead_units (a : (RingHom.ker r).primeCompl) :
    IsUnit (((algebraMap D (FractionRing D)).comp r) a) := by
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have h : r (a : A) = 0 :=
    IsFractionRing.injective D (FractionRing D) (hz.trans (map_zero _).symm)
  exact a.2 h

def sectionRead : SectionLocal r →+* FractionRing D :=
  IsLocalization.lift (sectionRead_units r)

theorem sectionRead_mk (a : A) :
    sectionRead r (algebraMap A (SectionLocal r) a) = algebraMap D (FractionRing D) (r a) :=
  IsLocalization.lift_eq (sectionRead_units r) a

variable (s : D →+* A)

private theorem sectionCoeff_units (hs : Function.LeftInverse r s) (d : nonZeroDivisors D) :
    IsUnit (((algebraMap A (SectionLocal r)).comp s) d) := by
  let x : (RingHom.ker r).primeCompl := ⟨s d, by
    change r (s d) ≠ 0
    rw [hs (d : D)]
    exact mem_nonZeroDivisors_iff_ne_zero.mp d.2⟩
  exact IsLocalization.map_units (SectionLocal r) x

def sectionCoeff (hs : Function.LeftInverse r s) : FractionRing D →+* SectionLocal r :=
  IsLocalization.lift (sectionCoeff_units r s hs)

theorem sectionCoeff_mk (hs : Function.LeftInverse r s) (d : D) :
    sectionCoeff r s hs (algebraMap D (FractionRing D) d) = algebraMap A (SectionLocal r) (s d) :=
  IsLocalization.lift_eq (sectionCoeff_units r s hs) d

theorem sectionRead_sectionCoeff (hs : Function.LeftInverse r s) : (sectionRead r).comp (sectionCoeff r s hs) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors D)
  apply RingHom.ext
  intro d
  change sectionRead r (sectionCoeff r s hs (algebraMap D (FractionRing D) d)) =
    algebraMap D (FractionRing D) d
  rw [sectionCoeff_mk, sectionRead_mk, hs d]

theorem sectionRead_surjective (hs : Function.LeftInverse r s) : Function.Surjective (sectionRead r) := by
  intro u
  exact ⟨sectionCoeff r s hs u, RingHom.congr_fun (sectionRead_sectionCoeff r s hs) u⟩

theorem sectionRead_ker (hs : Function.LeftInverse r s) :
    RingHom.ker (sectionRead r) = IsLocalRing.maximalIdeal (SectionLocal r) :=
  IsLocalRing.eq_maximalIdeal
    (RingHom.ker_isMaximal_of_surjective (sectionRead r) (sectionRead_surjective r s hs))

def sectionResidueEquiv (hs : Function.LeftInverse r s) :
    (SectionLocal r ⧸ IsLocalRing.maximalIdeal (SectionLocal r)) ≃+* FractionRing D :=
  (Ideal.quotEquivOfEq (sectionRead_ker r s hs).symm).trans
    (RingHom.quotientKerEquivOfSurjective (sectionRead_surjective r s hs))

#print axioms sectionRead_mk
#print axioms sectionCoeff_mk
#print axioms sectionRead_sectionCoeff
#print axioms sectionRead_ker
#print axioms sectionResidueEquiv
end HigherReconstruction.D5Contact.HROriginalSectionLocalization
