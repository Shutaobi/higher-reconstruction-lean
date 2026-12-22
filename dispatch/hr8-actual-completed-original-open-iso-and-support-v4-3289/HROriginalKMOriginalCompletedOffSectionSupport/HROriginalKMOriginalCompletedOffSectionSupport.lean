import HROriginalKMOriginalCompletedOffSectionIso
import D5ActualCompletedOffSectionJacobianSupport

/-! The equation-level off-section open used in the native
isomorphism is the literal complement of the original marked
section and agrees with the relative Jacobian complement. -/
open AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalCompletedOffSectionSupport
open HigherReconstruction.D5ActualAffine HROriginalCompletedOffSectionIso
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)

theorem actualCompletedOffSectionOpen_iff_not_section (P : PrimeSpectrum (Local.BaseRing c)) :
    P ∈ (originalCompletedOffSectionOpen c : Set (PrimeSpectrum (Local.BaseRing c))) ↔
      ¬ RingHom.ker (Local.readSection c) ≤ P.asIdeal := by
  change (Local.dy c ∉ P.asIdeal ∨ Local.dz c ∉ P.asIdeal) ↔ _
  rw [nativeActualCompletedSection_mem_iff_pair]
  classical
  exact not_and_or.symm

theorem actualCompletedOffSectionOpen_iff_not_relativeJacobian (P : PrimeSpectrum (Local.BaseRing c)) :
    P ∈ (originalCompletedOffSectionOpen c : Set (PrimeSpectrum (Local.BaseRing c))) ↔
      ¬ nativeActualCompletedRelativeJacobian c ≤ P.asIdeal := by
  change (P ∈ PrimeSpectrum.basicOpen (Local.dy c) ∨
      P ∈ PrimeSpectrum.basicOpen (Local.dz c)) ↔ _
  exact nativeActualCompleted_offSection_iff_not_relativeJacobian c P

theorem actualCompletedOffSectionOpen_eq_complement :
    (originalCompletedOffSectionOpen c : Set (PrimeSpectrum (Local.BaseRing c))) =
      (PrimeSpectrum.zeroLocus (RingHom.ker (Local.readSection c) : Set (Local.BaseRing c)))ᶜ := by
  ext P
  exact actualCompletedOffSectionOpen_iff_not_section c P

#print axioms actualCompletedOffSectionOpen_iff_not_section
#print axioms actualCompletedOffSectionOpen_iff_not_relativeJacobian
#print axioms actualCompletedOffSectionOpen_eq_complement
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalCompletedOffSectionSupport
