import HigherReconstruction.HRMarkedCFRealActualCollarInnerRead31
import HigherReconstruction.HRMarkedCFRealActualCollarOuterRead31
import HigherReconstruction.HRMarkedCFRealActualCollarNormalRead31

/-! Same genuine original positive real collar is faithful as a map
to literal parent coordinates: recover the normal, then the same two
typed factor charts. This is local chart injectivity, not a proof
that the full compactification is a manifold with corners. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
set_option maxHeartbeats 1480000
set_option synthInstance.maxHeartbeats 155000

abbrev CFRealActualPositiveCollarData31 :=
  ((cfRealNearInner31 F h).X (K:=K) × (cfRealNearOuter31 F h).X (K:=K)) × {s : K // 0<s}

def cfRealNearActualParentMap31 (p : CFRealActualPositiveCollarData31 (K:=K) F h) :
    Vertex b m → K × K := cfRealNearParentPoint31 F h p.1.1 p.1.2 p.2.val

theorem cfRealNearActualParentMap_injective31 :
    Function.Injective (cfRealNearActualParentMap31 (K:=K) F h) := by
  intro p q eq
  have Hp : cfRealNearParentPoint31 F h p.1.1 p.1.2 p.2.val =
      cfRealNearParentPoint31 F h q.1.1 q.1.2 q.2.val := eq
  have e := congrArg (cfRealNearCenterScale31 F h) Hp
  rw [cfRealNearCenterScale_read31 F h p.1.1 p.1.2 p.2.val,
    cfRealNearCenterScale_read31 F h q.1.1 q.1.2 q.2.val] at e
  have ec := congrArg (fun u : K × K => u.1) e
  have hc : cfRealNearCenter31 F h p.1.2 = cfRealNearCenter31 F h q.1.2 := ec
  have hs : p.2.val = q.2.val := congrArg Prod.snd e
  apply Prod.ext
  · apply Prod.ext
    · apply cfRealFactorPoint_injective31
      funext v
      have E : cfAffinePointNormalize31 (cfRealNearCenter31 F h p.1.2) p.2.val
          (cfRealNearParentPoint31 F h p.1.1 p.1.2 p.2.val (cfRealNearInnerOriginalVertex31 F v)) =
        cfAffinePointNormalize31 (cfRealNearCenter31 F h q.1.2) q.2.val
          (cfRealNearParentPoint31 F h q.1.1 q.1.2 q.2.val (cfRealNearInnerOriginalVertex31 F v)) := by
        rw [congrFun Hp (cfRealNearInnerOriginalVertex31 F v),hc,hs]
      exact (cfRealNearInnerOriginalInverse31 F h p.1.1 p.1.2 p.2.val (ne_of_gt p.2.property) v).symm.trans
        (E.trans (cfRealNearInnerOriginalInverse31 F h q.1.1 q.1.2 q.2.val (ne_of_gt q.2.property) v))
    · apply cfRealFactorPoint_injective31
      have E : cfRealNearOuterReadPoint31 F (cfRealNearCenter31 F h p.1.2)
          (cfRealNearParentPoint31 F h p.1.1 p.1.2 p.2.val) =
        cfRealNearOuterReadPoint31 F (cfRealNearCenter31 F h q.1.2)
          (cfRealNearParentPoint31 F h q.1.1 q.1.2 q.2.val) := by rw [Hp,hc]
      exact (cfRealNearOuterOriginalPoints31 F h p.1.1 p.1.2 p.2.val).symm.trans
        (E.trans (cfRealNearOuterOriginalPoints31 F h q.1.1 q.1.2 q.2.val))
  · exact Subtype.ext hs

#print axioms cfRealNearActualParentMap_injective31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
