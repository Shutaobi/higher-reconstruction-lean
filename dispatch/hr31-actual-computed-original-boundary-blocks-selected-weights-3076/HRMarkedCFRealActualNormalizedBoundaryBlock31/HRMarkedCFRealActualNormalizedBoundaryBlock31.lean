import HigherReconstruction.HRMarkedCFRealComputedOriginalFaceRows31

/-! The genuinely computed Type-(a) normal restriction has the exact
two original graph blocks. All four cases follow from actual parent
edges; the mixed directions are the zero original chart directions. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 145000

def cfRealActualNormalizedBoundaryRows31 (x : (cfRealInnerActualGraph31 F L h).X (K:=K))
    (y : (cfRealOuterActualGraph31 F L h).X (K:=K)) :
    Matrix (CFRealActualAxes31 F L h) (CFRealActualAxes31 F L h) K :=
  Matrix.of fun a c =>
    let j := Sum.elim some (fun _ => none) c
    let l := Sum.elim (fun _ => none) some c
    Sum.elim (fun e => cfRealActualInnerRegularized31 F L h x e j)
      (fun e => cfRealActualOuterBoundary31 F L h x y e j l) a

theorem cfRealActualNormalizedBoundaryBlock31 (x : (cfRealInnerActualGraph31 F L h).X (K:=K))
    (y : (cfRealOuterActualGraph31 F L h).X (K:=K)) :
    cfRealActualNormalizedBoundaryRows31 F L h x y =
      Matrix.fromBlocks ((cfRealInnerActualGraph31 F L h).rows x) 0 0
        ((cfRealOuterActualGraph31 F L h).rows y) := by
  apply Matrix.ext
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      exact (cfRealActualInner_isFactor31 F L h x i (some j)).trans
        (cfRealFactorDirectionalRow_some31 _ x i j)
    | inr j =>
      exact (cfRealActualInner_isFactor31 F L h x i none).trans
        (cfRealFactorDirectionalRow_none31 _ x i)
  | inr i =>
    cases j with
    | inl j =>
      exact (cfRealActualOuter_isFactor31 F L h x y i (some j) none).trans
        (cfRealFactorDirectionalRow_none31 _ y i)
    | inr j =>
      exact (cfRealActualOuter_isFactor31 F L h x y i none (some j)).trans
        (cfRealFactorDirectionalRow_some31 _ y i j)

#print axioms cfRealActualNormalizedBoundaryBlock31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
