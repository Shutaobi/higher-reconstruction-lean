import HigherReconstruction.HRMarkedCFActualFactorChartTopology31

/-! Joint continuity of the exact original real affine insertion
(point and velocity), with all four scalar parameters allowed to
vary. Supplies the actual factor chart, not an arbitrary integral. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology
universe z u
variable {K : Type z} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
variable {J : Type u} [TopologicalSpace J]
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 145000

theorem cfRealAffinePair_joint_continuous31 (a s da ds : J → K) (P : J → CFRealPointDirection31 K)
    (ha : Continuous a) (hs : Continuous s) (hda : Continuous da) (hds : Continuous ds)
    (hP : Continuous P) :
    Continuous (fun t => cfRealApplyAffinePair31 (a t) (s t) (da t) (ds t) (P t)) := by
  have px : Continuous (fun t => (P t).1.1) := continuous_fst.comp (continuous_fst.comp hP)
  have py : Continuous (fun t => (P t).1.2) := continuous_snd.comp (continuous_fst.comp hP)
  have vx : Continuous (fun t => (P t).2.1) := continuous_fst.comp (continuous_snd.comp hP)
  have vy : Continuous (fun t => (P t).2.2) := continuous_snd.comp (continuous_snd.comp hP)
  exact ((ha.add (hs.mul px)).prodMk (hs.mul py)).prodMk
    (((hda.add (hds.mul px)).add (hs.mul vx)).prodMk ((hds.mul py).add (hs.mul vy)))

#print axioms cfRealAffinePair_joint_continuous31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
