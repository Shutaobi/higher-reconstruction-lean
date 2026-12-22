import HROriginalKMSectionLocalizationResidue
import HROriginalKMActualD5CompletedTargetDiskScalar
import HigherReconstruction.D5GeoCoordinates

/-! The literal ambient and hypersurface local rings at the original
generic singular section. Their residue fields are the fraction
field of the same actual disk, with the actual coefficient field
splittings. Neither localization is replaced by a formal germ. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open GenericDoubleRoot Singular HROriginalKMTargetSingularAxis
open HigherReconstruction.D5Contact.HROriginalSectionLocalization
universe u
variable {K : Type u} [Field K] (c : K)

abbrev originalD5AmbientAxisRead : S K →+* Base K := (singSection c).toRingHom

abbrev OriginalD5AmbientGenericLocal := SectionLocal (originalD5AmbientAxisRead c)

def originalD5AmbientGenericCoeff : Generic K →+* OriginalD5AmbientGenericLocal c :=
  sectionCoeff (originalD5AmbientAxisRead c) Section.axis.toRingHom (Section.on_axis c)

theorem originalD5AmbientGenericCoeff_read (t : Base K) :
    originalD5AmbientGenericCoeff c (algebraMap (Base K) (Generic K) t) =
      algebraMap (S K) (OriginalD5AmbientGenericLocal c) (Section.axis t) :=
  sectionCoeff_mk (originalD5AmbientAxisRead c) Section.axis.toRingHom (Section.on_axis c) t

def originalD5AmbientGenericResidueEquiv :
    (OriginalD5AmbientGenericLocal c ⧸ IsLocalRing.maximalIdeal (OriginalD5AmbientGenericLocal c))
      ≃+* Generic K :=
  sectionResidueEquiv (originalD5AmbientAxisRead c) Section.axis.toRingHom (Section.on_axis c)

variable [CharZero K]

abbrev OriginalD5TargetGenericLocal := SectionLocal (actualD5TargetAxisRead c)

def originalD5TargetGenericCoeff : Generic K →+* OriginalD5TargetGenericLocal c :=
  sectionCoeff (actualD5TargetAxisRead c) (originalD5TargetDiskRead c)
    (originalD5TargetDiskRead_axis_leftInverse c)

theorem originalD5TargetGenericCoeff_read (t : Base K) :
    originalD5TargetGenericCoeff c (algebraMap (Base K) (Generic K) t) =
      algebraMap (Local.BaseRing c) (OriginalD5TargetGenericLocal c) (originalD5TargetDiskRead c t) :=
  sectionCoeff_mk (actualD5TargetAxisRead c) (originalD5TargetDiskRead c)
    (originalD5TargetDiskRead_axis_leftInverse c) t

def originalD5TargetGenericResidueEquiv :
    (OriginalD5TargetGenericLocal c ⧸ IsLocalRing.maximalIdeal (OriginalD5TargetGenericLocal c))
      ≃+* Generic K :=
  sectionResidueEquiv (actualD5TargetAxisRead c) (originalD5TargetDiskRead c)
    (originalD5TargetDiskRead_axis_leftInverse c)

#print axioms originalD5AmbientGenericCoeff_read
#print axioms originalD5AmbientGenericResidueEquiv
#print axioms originalD5TargetGenericCoeff_read
#print axioms originalD5TargetGenericResidueEquiv
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
