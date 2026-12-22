import HigherReconstruction.HRMarkedCFRealActualVaryingAngularRows31
import HigherReconstruction.HRMarkedCFRealActualBoundaryMatrixLimit31

/-! The same original whole face matrix, now with both actual factor
parameters varying as well as the positive normal position and its
tangent. The limit uses the exact same checked normalized two blocks. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 165000

def cfRealActualJointPositive31 (x : (cfRealNearInner31 F h).X (K:=K))
    (y : (cfRealNearOuter31 F h).X (K:=K)) : Filter (CFRealJointNormalInput31 (K:=K) F h) :=
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
  𝓝[{t : CFRealJointNormalInput31 (K:=K) F h | 0<t.2.1}] ((x,y),(0,0))

theorem cfRealActualJointRawMatrix_tendsto31 (x : (cfRealNearInner31 F h).X (K:=K))
    (y : (cfRealNearOuter31 F h).X (K:=K)) :
    letI : TopologicalSpace (Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K) :=
      cfEntrywiseMatrixTopology31 (CFRealActualNearAxis31 F h) K
    Filter.Tendsto (fun t : CFRealJointNormalInput31 (K:=K) F h => cfRealActualNearRawMatrix31 F h t.1.1 t.1.2 t.2)
      (cfRealActualJointPositive31 F h x y)
      (𝓝 (cfRealActualNormalizedBoundaryRows31 F (cfActualRealFaceLabels31 F) h x y)) := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
  let w : CFRealJointNormalInput31 (K:=K) F h := ((x,y),(0,0))
  apply (cfEntrywiseMatrixTendsto31 _ _ _).mpr
  intro i c
  let j := Sum.elim some (fun _ => none) c
  let l := Sum.elim (fun _ => none) some c
  cases i with
  | inl i =>
    have ht : Filter.Tendsto (fun t : CFRealJointNormalInput31 (K:=K) F h =>
        cfRealActualInnerRegularized31 F (cfActualRealFaceLabels31 F) h t.1.1 i j)
        (cfRealActualJointPositive31 F h x y)
        (𝓝 (cfRealActualInnerRegularized31 F (cfActualRealFaceLabels31 F) h x i j)) :=
      ((cfRealActualInnerRegularized_joint31 (K:=K) F h i j).tendsto w).mono_left nhdsWithin_le_nhds
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin (a := w)
      (s := {t : CFRealJointNormalInput31 (K:=K) F h | 0<t.2.1})] with t ht
    exact (cfRealActualInternalRawRow_eq31 F h t.1.1 t.1.2 j l i t.2 ht).symm
  | inr i =>
    exact (cfRealActualExteriorRaw_jointAt31 F h i j l x y).tendsto.mono_left nhdsWithin_le_nhds

#print axioms cfRealActualJointRawMatrix_tendsto31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
