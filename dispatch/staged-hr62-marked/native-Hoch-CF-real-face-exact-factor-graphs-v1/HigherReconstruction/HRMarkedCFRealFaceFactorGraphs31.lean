import HigherReconstruction.HRMarkedCFActualFactorPacket31
import HigherReconstruction.HRMarkedCFRealFaceInnerArcs31
import HigherReconstruction.HRMarkedCFRealFaceOutsideArcs31

/-! The two actual factors of a surviving original CF Type-(a) face.
This fixes the original graph vertices and arrows before any analytic
product/Fubini law is invoked. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open Motion.Stokes.Configuration
open FaceCensus
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 145000

def cfActualInnerFactor31 (h : F.Clean) :
    CFActualFactorPacket31 F.aerials.card F.grounds.card (↥F.inner) (cfDecodeInnerArc31 F L) :=
  cfActualFactorPacket31 _ (by rw [Fintype.card_coe,h.1];rfl) F.nontrivial
    (cfDecodeInnerArc_inj31 F L) (cfDecodeInnerArc_proper31 F L)

def cfActualOutsideFactor31 (h : F.Clean) :
    CFActualFactorPacket31 (b+1-F.aerials.card) (m-F.grounds.card+1)
      (↥(cfRealFaceOuterArcset31 F)) (cfDecodeOutsideArc31 F L) :=
  cfActualFactorPacket31 _ (by rw [Fintype.card_coe,cfRealFaceOuterDimActual31 F h];rfl)
    F.quotient_nontrivial (cfDecodeOutsideArc_inj31 F L h) (cfDecodeOutsideArc_proper31 F L)

theorem cfActualInnerFactor_edges31 (h : F.Clean) (e : (cfActualInnerFactor31 F L h).factor.Axis) :
    L.innerArc ((cfActualInnerFactor31 F L h).factor.edge e) =
      ((cfActualInnerFactor31 F L h).axes e).val := by
  rw [(cfActualInnerFactor31 F L h).edge e,cfDecodeInnerArc_read31]

theorem cfActualOutsideFactor_edges31 (h : F.Clean) (e : (cfActualOutsideFactor31 F L h).factor.Axis) :
    L.outerArc ((cfActualOutsideFactor31 F L h).factor.edge e) =
      F.contracted (cfOriginalOutsideArc31 F ((cfActualOutsideFactor31 F L h).axes e)) := by
  rw [(cfActualOutsideFactor31 F L h).edge e,cfDecodeOutsideArc_read31]

#print axioms cfActualInnerFactor_edges31
#print axioms cfActualOutsideFactor_edges31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
