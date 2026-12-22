import HigherReconstruction.D5GeoStalk
import HROriginalKMOriginalCompletedChartPushoutOverWire

/-! The completed scalar of the published independent graph is the
completion of the *same* affine arc contraction target.  This is a
comparison of the actual scalar maps, not a regular-fiber assertion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire

open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcRingPushout
open HROriginalKMOriginalWireArcScalarSquare
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)

theorem wireToActualCompletedTarget_is_same_adic :
    wireToActualCompletedTarget c i hi =
      (completion c).toRingHom.comp
        ((algebraMap (Surface c) (AdicCompletion (closed c) (Surface c))).comp
          (wireToAffineArc c i hi)) := by
  apply RingHom.ext
  intro a
  exact (completion_apply c (wireToAffineArc c i hi a)).symm

theorem wireToActualCompletedTarget_is_same_origin_stalk_adic :
    wireToActualCompletedTarget c i hi =
      (stalkCompletion c).toRingHom.comp
        ((algebraMap (Stalk c) (AdicCompletion (atOrigin c) (Stalk c))).comp
          ((algebraMap (Surface c) (Stalk c)).comp (wireToAffineArc c i hi))) := by
  apply RingHom.ext
  intro a
  exact (stalkCompletion_apply c (wireToAffineArc c i hi a)).symm

#print axioms wireToActualCompletedTarget_is_same_adic
#print axioms wireToActualCompletedTarget_is_same_origin_stalk_adic
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
