import HigherReconstruction.HRMarkedCFRealFactorPointFaithful31
import HigherReconstruction.HRMarkedCFRealActualNearOriginalPairs31

/-! With an actual collapsing aerial, the first literal selected
aerial reads (t,s) and (dt,ds). Thus the original parent determines
the true collar centre and inward normal, also when the outside
factor has no aerial. No scope claim about manifold corners. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

theorem cfRealActualInnerAerialTag31 (i : Fin F.aerials.card) :
    cfRealInsertionTag31 F (cfActualRealFaceLabels31 F)
        (.inl (((cfActualRealFaceLabels31 F).ia i).val)) = .inl (.inl i) := by
  have w : inside F.aerials F.grounds (.inl (((cfActualRealFaceLabels31 F).ia i).val)) :=
    ((cfActualRealFaceLabels31 F).ia i).property
  rw [cfRealInsertionTag31,dif_pos w]
  change Sum.inl (Sum.inl ((cfActualRealFaceLabels31 F).ia.symm
    ((cfActualRealFaceLabels31 F).ia i))) = Sum.inl (Sum.inl i)
  rw [Equiv.symm_apply_apply]

def cfRealNearInnerAerialAnchor31 (ha : 0<F.aerials.card) : Fin (b+1) :=
  ((cfActualRealFaceLabels31 F).ia ⟨0,ha⟩).val

variable (h : F.Clean) (x : (cfRealNearInner31 F h).X (K:=K))
  (y : (cfRealNearOuter31 F h).X (K:=K))

theorem cfRealNearAerialAnchor_pair31 (ha : 0<F.aerials.card) (s ds : K)
    (j : Option (cfRealNearInner31 F h).Axis) (l : Option (cfRealNearOuter31 F h).Axis) :
    let q := cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) y l
      (cfRealOuterMark31 F (cfActualRealFaceLabels31 F))
    cfRealNearDirectionPair31 F h x y s ds j l (.inl (cfRealNearInnerAerialAnchor31 F ha)) =
      ((q.1.1,s),(q.2.1,ds)) := by
  let q := cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) y l
    (cfRealOuterMark31 F (cfActualRealFaceLabels31 F))
  have ht : cfRealInsertionTag31 F (cfActualRealFaceLabels31 F)
      (.inl (cfRealNearInnerAerialAnchor31 F ha)) = .inl (.inl ⟨0,ha⟩) :=
    cfRealActualInnerAerialTag31 F ⟨0,ha⟩
  unfold cfRealNearDirectionPair31 cfRealInsertPair31
  rw [ht]
  change cfRealApplyAffinePair31 q.1.1 s q.2.1 ds
      (cfRealFactorDirectionalPair31 (cfRealNearInner31 F h) x j (.inl ⟨0,ha⟩)) =
    ((q.1.1,s),(q.2.1,ds))
  rw [cfRealFactorFirstAirDirectional31 (cfRealNearInner31 F h) ha x j]
  simp [cfRealApplyAffinePair31,cfAffinePoint31,cfAffineVelocity31]

theorem cfRealNearAerialAnchor_point31 (ha : 0<F.aerials.card) (s : K) :
    cfRealNearParentPoint31 F h x y s (.inl (cfRealNearInnerAerialAnchor31 F ha)) =
      (cfRealNearCenter31 F h y,s) := by
  have hp := cfRealNearDirectionPair_point31 F h x y s 0 none none
    (.inl (cfRealNearInnerAerialAnchor31 F ha))
  exact hp.symm.trans (congrArg Prod.fst (cfRealNearAerialAnchor_pair31 F h x y ha s 0 none none))

#print axioms cfRealActualInnerAerialTag31
#print axioms cfRealNearAerialAnchor_pair31
#print axioms cfRealNearAerialAnchor_point31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
