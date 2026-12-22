import HigherReconstruction.HRMarkedCFRealActualFactorCoordinates31
import HigherReconstruction.HRMarkedCFRealOriginalInsertionTag31

/-! One real-center gluing chart's values and first directions on the
actual labelled parent graph. The marked collapsed vertex is the same
one defined by the original consecutive ground block. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 140000

abbrev CFRealPointDirection31 (K : Type z) := (K × K) × (K × K)

def cfRealApplyAffinePair31 (a s da ds : K) (p : CFRealPointDirection31 K) : CFRealPointDirection31 K :=
  (cfAffinePoint31 a s p.1,cfAffineVelocity31 da ds s p.1 p.2)

def cfRealInsertPair31 (a s da ds : K) (P : CFRealInnerVertex31 F → CFRealPointDirection31 K)
    (Q : CFRealOuterVertex31 F → CFRealPointDirection31 K) (v : Vertex b m) : CFRealPointDirection31 K :=
  Sum.elim (fun i => cfRealApplyAffinePair31 a s da ds (P i)) Q (cfRealInsertionTag31 F L v)

theorem cfRealInsertPair_face31 (a da : K) (P : CFRealInnerVertex31 F → CFRealPointDirection31 K)
    (Q : CFRealOuterVertex31 F → CFRealPointDirection31 K) (v : Vertex b m)
    (hm : Q (cfRealOuterMark31 F L) = ((a,0),(da,0))) :
    cfRealInsertPair31 F L a 0 da 0 P Q v = Q (cfDecodeOutsideTarget31 F L v) := by
  unfold cfRealInsertPair31
  by_cases hz : inside F.aerials F.grounds v
  · simp only [cfRealInsertionTag31,dif_pos hz,Sum.elim_inl]
    have hq : cfDecodeOutsideTarget31 F L v = cfRealOuterMark31 F L := by
      simp [cfDecodeOutsideTarget31,cfRealOuterMark31,hz]
    rw [hq,hm]
    simp [cfRealApplyAffinePair31,cfAffinePoint31,cfAffineVelocity31]
  · simp only [cfRealInsertionTag31,dif_neg hz,Sum.elim_inr]

#print axioms cfRealInsertPair_face31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
