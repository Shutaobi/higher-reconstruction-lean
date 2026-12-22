import HROriginalKMOriginalFormalAmbientCompletion
import D5ActualCompletedNoetherianInput0316
import HigherReconstruction.D5GeoNormality

/-! The true completed contraction target is the D5 hypersurface in
the same original completed formal ambient. 0316 gives ambient
Noetherianity using the original unquotiented adic comparison; the
existing D5 derivation uses the regular parameter theorem
(032C, 0AFS, 00NQ), complete-intersection depth (00NQ, 02JN), and
Serre's criterion (031S) on its actual R1 and S2 witnesses. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine
open GenericDoubleRoot Height
open HROriginalKMCompletedNoetherianInput
universe u
variable (K : Type u) [Field K]

theorem originalFormalAmbient_noetherian_of_tag0316 (tag0316 : AdicCompletionNoetherian0316.{u}) :
    IsNoetherianRing (S K) := by
  letI : IsNoetherianRing (Base K) := disk_noetherian
  have h : IsNoetherianRing (Poly K) := inferInstance
  letI : IsNoetherianRing (AdicCompletion (origin K) (Poly K)) :=
    tag0316 (Poly K) (origin K) h
  letI := originalFormalAmbientAlgebra K
  let e := originalFormalAmbientCompletion K
  exact isNoetherianRing_of_surjective (AdicCompletion (origin K) (Poly K))
    (S K) e.toRingEquiv.toRingHom e.surjective

variable [CharZero K] (c : K)
theorem actualD5CompletedTarget_normal_of_namedInputs
    (tag0316 : AdicCompletionNoetherian0316.{u}) (regular : RegularParameter K)
    (cm : HypersurfaceCM K) (serre : Serre (S K)) :
    Normal (Local.BaseRing c) :=
  Local.normal c (originalFormalAmbient_noetherian_of_tag0316 K tag0316) regular cm serre

theorem actualD5CompletedTarget_domain_of_namedInputs
    (tag0316 : AdicCompletionNoetherian0316.{u}) (regular : RegularParameter K)
    (cm : HypersurfaceCM K) (serre : Serre (S K)) :
    IsDomain (Local.BaseRing c) :=
  (actualD5CompletedTarget_normal_of_namedInputs K c tag0316 regular cm serre).1

#print axioms originalFormalAmbient_noetherian_of_tag0316
#print axioms actualD5CompletedTarget_normal_of_namedInputs
#print axioms actualD5CompletedTarget_domain_of_namedInputs
end HigherReconstruction.D5Contact.Formal.Geometry.Affine
