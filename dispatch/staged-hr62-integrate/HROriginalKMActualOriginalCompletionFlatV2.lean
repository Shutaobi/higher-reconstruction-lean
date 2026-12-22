import HROriginalKMOriginalNoetherianStalk
import HROriginalKMOriginalArcAdicMaps
import D5ActualLocalizationFlatBasic
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-! Flatness of the actual affine contraction's completion, for the
exact algebra used in the second stage. The original stalk completion
equivalence identifies the completed algebra; its scalar tower uses
the already verified equality with the original morphism. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMActualOriginalCompletionFlat

open GenericDoubleRoot Weyl Singular HROriginalKMOriginalNoetherianStalk
open HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5ActualAffine
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K)

theorem actualD5CompletedStalk_flat :
    letI : Algebra (Stalk c) (Local.BaseRing c) := stalkAlgebra c
    Module.Flat (Stalk c) (Local.BaseRing c) := by
  letI : Algebra (Stalk c) (Local.BaseRing c) := stalkAlgebra c
  letI : IsNoetherianRing (Stalk c) := actualD5ClosedStalk_noetherian c
  letI : Module.Flat (Stalk c) (AdicCompletion (atOrigin c) (Stalk c)) :=
    AdicCompletion.flat_of_isNoetherian (atOrigin c)
  exact Module.Flat.of_linearEquiv (stalkCompletion c).symm.toLinearEquiv

theorem actualD5CompletedScalarTower :
    letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
    letI : Algebra (Stalk c) (Local.BaseRing c) := stalkAlgebra c
    IsScalarTower (Surface c) (Stalk c) (Local.BaseRing c) := by
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  letI : Algebra (Stalk c) (Local.BaseRing c) := stalkAlgebra c
  refine ⟨fun a b z => ?_⟩
  have hab : (a • b : Stalk c) = algebraMap (Surface c) (Stalk c) a * b :=
    Algebra.smul_def a b
  calc
    (a • b) • z = stalkMap c (a • b) * z := Algebra.smul_def (a • b) z
    _ = (morphism c a * stalkMap c b) * z := by rw [hab, map_mul, stalkMap_apply]
    _ = morphism c a * (stalkMap c b * z) := mul_assoc _ _ _
    _ = morphism c a * (b • z) :=
      congrArg (fun x => morphism c a * x) (Algebra.smul_def b z).symm
    _ = a • (b • z) := (Algebra.smul_def a (b • z)).symm

theorem actualOriginalSurfaceCompletionFlat :
    letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
    Module.Flat (Surface c) (Local.BaseRing c) := by
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  letI : Algebra (Stalk c) (Local.BaseRing c) := stalkAlgebra c
  letI : Module.Flat (Surface c) (Stalk c) := actualLocalizationRing_flat (Surface c) (Stalk c) (denominators c)
  letI : Module.Flat (Stalk c) (Local.BaseRing c) := actualD5CompletedStalk_flat c
  letI : IsScalarTower (Surface c) (Stalk c) (Local.BaseRing c) := actualD5CompletedScalarTower c
  exact actualFlat_through_algebra (Surface c) (Stalk c) (Local.BaseRing c)

#print axioms actualD5CompletedStalk_flat
#print axioms actualD5CompletedScalarTower
#print axioms actualOriginalSurfaceCompletionFlat
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMActualOriginalCompletionFlat
