import HigherReconstruction.HRMarkedCFRealActualNearParentPoints31

/-! The actual positive-scale insertion coordinates with arbitrary
chosen original factor directions. The point does not depend on that
direction; every original ground has zero imaginary coordinate and
zero imaginary tangent, including the moving merged-ground direction. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 155000

def cfRealNearDirectionPair31 (s ds : K) (j : Option (cfRealNearInner31 F h).Axis)
    (l : Option (cfRealNearOuter31 F h).Axis) (v : Vertex b m) : CFRealPointDirection31 K :=
  let P := cfRealFactorDirectionalPair31 (cfRealNearInner31 F h) x j
  let Q := cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) y l
  let z := Q (cfRealOuterMark31 F (cfActualRealFaceLabels31 F))
  cfRealInsertPair31 F (cfActualRealFaceLabels31 F) z.1.1 s z.2.1 ds P Q v

theorem cfRealNearDirectionPair_point31 (s ds : K) (j : Option (cfRealNearInner31 F h).Axis)
    (l : Option (cfRealNearOuter31 F h).Axis) (v : Vertex b m) :
    (cfRealNearDirectionPair31 F h x y s ds j l v).1 = cfRealNearParentPoint31 F h x y s v := by
  unfold cfRealNearDirectionPair31 cfRealNearParentPoint31 cfRealInsertPair31
  cases e : cfRealInsertionTag31 F (cfActualRealFaceLabels31 F) v <;> rfl

omit [LinearOrder K] in
theorem cfRealAffinePair_realGround31 (a s da ds : K) (p : CFRealPointDirection31 K)
    (hp : p.1.2 = 0) (hv : p.2.2 = 0) :
    (cfRealApplyAffinePair31 a s da ds p).1.2 = 0 ∧
      (cfRealApplyAffinePair31 a s da ds p).2.2 = 0 := by
  simp [cfRealApplyAffinePair31,cfAffinePoint31,cfAffineVelocity31,hp,hv]

theorem cfRealNearDirectionPair_ground31 (s ds : K) (j : Option (cfRealNearInner31 F h).Axis)
    (l : Option (cfRealNearOuter31 F h).Axis) (i : Fin m) :
    (cfRealNearDirectionPair31 F h x y s ds j l (.inr i)).1.2 = 0 ∧
      (cfRealNearDirectionPair31 F h x y s ds j l (.inr i)).2.2 = 0 := by
  let P := cfRealFactorDirectionalPair31 (cfRealNearInner31 F h) x j
  let Q := cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) y l
  let z := Q (cfRealOuterMark31 F (cfActualRealFaceLabels31 F))
  let e := cfRealInsertPair31 F (cfActualRealFaceLabels31 F) z.1.1 s z.2.1 ds P Q (.inr i)
  change e.1.2 = 0 ∧ e.2.2 = 0
  by_cases hi : i ∈ F.grounds
  · let p := (cfActualRealFaceLabels31 F).ig.symm ⟨i,hi⟩
    have eq : e = cfRealApplyAffinePair31 z.1.1 s z.2.1 ds (P (.inr p)) := by
      simp [e,p,cfRealInsertPair31,cfRealInsertionTag31,inside,hi,cfInsideTarget31]
    rw [eq]
    have hr : P (.inr p) = (((P (.inr p)).1.1,0),((P (.inr p)).2.1,0)) :=
      cfRealFactorDirectionalGround31 (cfRealNearInner31 F h) x j p
    exact cfRealAffinePair_realGround31 _ _ _ _ _
      (congrArg (fun w : CFRealPointDirection31 K => w.1.2) hr)
      (congrArg (fun w : CFRealPointDirection31 K => w.2.2) hr)
  · let q := cfRealExactGroundOutside31 F ⟨i,hi⟩
    have eq : e = Q (.inr q) := by
      simp [e,q,cfRealInsertPair31,cfRealInsertionTag31,inside,hi,cfDecodeOutsideTarget31,
        cfRealExactGroundOutside31,cfActualRealFaceLabels31]
    rw [eq]
    have hr : Q (.inr q) = (((Q (.inr q)).1.1,0),((Q (.inr q)).2.1,0)) :=
      cfRealFactorDirectionalGround31 (cfRealNearOuter31 F h) y l q
    exact ⟨congrArg (fun w : CFRealPointDirection31 K => w.1.2) hr,
      congrArg (fun w : CFRealPointDirection31 K => w.2.2) hr⟩

#print axioms cfRealNearDirectionPair_point31
#print axioms cfRealNearDirectionPair_ground31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
