import HigherReconstruction.HRMarkedCFRealPairAngularTopology31
import HigherReconstruction.HRMarkedCFRealActualExternalFaceContinuity31

/-! Joint continuity of the actual real-face angular paths as
tangential factors themselves vary. The inner regularized rows and
outer raw rows use the same original graph and chart configurations. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

theorem cfRealActualInnerRegularized_joint31 (e : (cfRealNearInner31 F h).Axis)
    (j : Option (cfRealNearInner31 F h).Axis) :
    letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
    letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
    Continuous (fun t : CFRealJointNormalInput31 (K:=K) F h =>
      cfRealActualInnerRegularized31 F (cfActualRealFaceLabels31 F) h t.1.1 e j) := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
  have hx : Continuous (fun t : CFRealJointNormalInput31 (K:=K) F h => t.1.1) :=
    continuous_fst.comp continuous_fst
  exact ((cfRealActualFactorSourceForm_continuous31 (K:=K) (cfRealNearInner31 F h) e j).comp hx).congr
    (fun t => (cfRealActualInner_isFactor31 F (cfActualRealFaceLabels31 F) h t.1.1 e j).symm)

theorem cfRealActualExteriorRaw_jointAt31 (e : (cfRealNearOuter31 F h).Axis)
    (j : Option (cfRealNearInner31 F h).Axis) (l : Option (cfRealNearOuter31 F h).Axis)
    (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K)) :
    letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
    letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
    ContinuousAt (fun t : CFRealJointNormalInput31 (K:=K) F h =>
      cfRealActualNearRawRow31 F h t.1.1 t.1.2 j l
        ((cfRealActualAxes31 F (cfActualRealFaceLabels31 F) h) (.inr e)).val t.2)
      ((x,y),(0,0)) := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
  let a := ((cfRealActualAxes31 F (cfActualRealFaceLabels31 F) h) (.inr e)).val
  exact cfRealPairAngular_continuousAt31
    (fun t : CFRealJointNormalInput31 (K:=K) F h => cfRealNearDirectionPair31 F h t.1.1 t.1.2 t.2.1 t.2.2 j l (.inl a.1))
    (fun t : CFRealJointNormalInput31 (K:=K) F h => cfRealNearDirectionPair31 F h t.1.1 t.1.2 t.2.1 t.2.2 j l a.2)
    (cfRealNearDirectionPair_joint_continuous31 (K:=K) F h j l (.inl a.1))
    (cfRealNearDirectionPair_joint_continuous31 (K:=K) F h j l a.2)
    ((x,y),(0,0)) (cfRealActualExternalFaceNoPole31 F h x y j l e)

#print axioms cfRealActualInnerRegularized_joint31
#print axioms cfRealActualExteriorRaw_jointAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
