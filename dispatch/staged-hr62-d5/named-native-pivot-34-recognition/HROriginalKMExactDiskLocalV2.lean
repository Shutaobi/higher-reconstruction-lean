import HROriginalKMExactDiskParameter
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! The nonunits of the exact original formal disk are exactly its
parameter ideal. The maximal ideal of the actual local-ring structure
is that same ideal, so t-adic completeness is maximal-ideal completeness. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K]

theorem actualArcDisk_nonunit_iff_tIdeal (a : Base K) :
    a ∈ nonunits (Base K) ↔ a ∈ tIdeal K := by
  change (¬ IsUnit a) ↔ a ∈ tIdeal K
  rw [tIdeal, actualArcDisk_parameter_residue, RingHom.mem_ker,
    MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]
  exact Iff.rfl

theorem actualArcDisk_isLocalRing : IsLocalRing (Base K) := by
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb
  exact (actualArcDisk_nonunit_iff_tIdeal (a + b)).mpr
    ((tIdeal K).add_mem ((actualArcDisk_nonunit_iff_tIdeal a).mp ha)
      ((actualArcDisk_nonunit_iff_tIdeal b).mp hb))

theorem actualArcDisk_maximalIdeal :
    letI := actualArcDisk_isLocalRing (K := K)
    IsLocalRing.maximalIdeal (Base K) = tIdeal K := by
  letI := actualArcDisk_isLocalRing (K := K)
  ext a
  exact (IsLocalRing.mem_maximalIdeal a).trans (actualArcDisk_nonunit_iff_tIdeal a)

#print axioms actualArcDisk_isLocalRing
#print axioms actualArcDisk_maximalIdeal
end HigherReconstruction.D5Contact.Formal.Geometry.Affine
