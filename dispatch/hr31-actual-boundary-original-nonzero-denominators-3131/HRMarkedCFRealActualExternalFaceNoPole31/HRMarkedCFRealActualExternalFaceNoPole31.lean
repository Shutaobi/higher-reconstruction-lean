import HigherReconstruction.HRMarkedCFRealActualFactorNoPole31
import HigherReconstruction.HRMarkedCFRealActualNearOriginalPairs31

/-! Nonzero normalized denominators at zero normal scale, for every
actual original exterior arc. Neither the direct point collision nor
its reflected version is silently evaluated at division by zero. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 150000

theorem cfRealActualExternalFaceNoPole31 (j : Option (cfRealNearInner31 F h).Axis)
    (l : Option (cfRealNearOuter31 F h).Axis) (e : (cfRealNearOuter31 F h).Axis) :
    let a := ((cfRealActualAxes31 F (cfActualRealFaceLabels31 F) h) (.inr e)).val
    let p := (cfRealNearDirectionPair31 F h x y 0 0 j l (.inl a.1)).1
    let q := (cfRealNearDirectionPair31 F h x y 0 0 j l a.2).1
    radius (q-p) ≠ 0 ∧ radius (q-bar p) ≠ 0 := by
  let L := cfActualRealFaceLabels31 F
  let T := cfActualOutsideFactor31 F L h
  let a := T.axes e
  let P := cfRealFactorDirectionalPair31 (cfRealNearInner31 F h) x j
  let Q := cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) y l
  let z := Q (cfRealOuterMark31 F L)
  let p := cfRealNearDirectionPair31 F h x y 0 0 j l (.inl a.val.1)
  let q := cfRealNearDirectionPair31 F h x y 0 0 j l a.val.2
  change radius (q.1-p.1) ≠ 0 ∧ radius (q.1-bar p.1) ≠ 0
  have hm : Q (cfRealOuterMark31 F L) = ((z.1.1,0),(z.2.1,0)) :=
    cfRealFactorDirectionalGround31 (cfRealNearOuter31 F h) y l (L.og.symm none)
  have hp : p = Q (.inl (cfDecodeOutsideArc31 F L a).1) := by
    change cfRealInsertPair31 F L z.1.1 0 z.2.1 0 P Q (.inl a.val.1) = _
    rw [cfRealInsertPair_face31 F L _ _ P Q _ hm,cfRealOuterTagSource31]
  have hq : q = Q (cfDecodeOutsideArc31 F L a).2 := by
    exact cfRealInsertPair_face31 F L _ _ P Q a.val.2 hm
  rw [hp,hq,← T.edge e]
  exact cfRealActualFactorNoPole31 (cfRealNearOuter31 F h) y e

#print axioms cfRealActualExternalFaceNoPole31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
