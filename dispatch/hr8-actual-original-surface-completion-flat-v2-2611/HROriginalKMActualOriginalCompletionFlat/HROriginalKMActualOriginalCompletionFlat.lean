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
  apply IsScalarTower.of_algebraMap_eq
  intro a
  change morphism c a = stalkMap c (algebraMap (Surface c) (Stalk c) a)
  exact (stalkMap_apply c a).symm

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
