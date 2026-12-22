import HigherReconstruction.HRMarkedCFRealAffinePairTopology31
import HigherReconstruction.HRMarkedCFRealActualNearOriginalPairs31

/-! The genuinely labeled parent chart's actual near configurations
and tangent coordinates are jointly continuous in both genuine
factor charts and in the two normal scalar parameters. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [TopologicalSpace K] [IsTopologicalRing K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 155000

abbrev CFRealJointNormalInput31 :=
  ((cfRealNearInner31 F h).X (K:=K) × (cfRealNearOuter31 F h).X (K:=K)) × (K × K)

theorem cfRealNearDirectionPair_joint_continuous31 (j : Option (cfRealNearInner31 F h).Axis)
    (l : Option (cfRealNearOuter31 F h).Axis) (v : Vertex b m) :
    letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
    letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
    Continuous (fun t : CFRealJointNormalInput31 (K:=K) F h =>
      cfRealNearDirectionPair31 F h t.1.1 t.1.2 t.2.1 t.2.2 j l v) := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
  have hX : Continuous (fun t : CFRealJointNormalInput31 (K:=K) F h => t.1.1) :=
    continuous_fst.comp continuous_fst
  have hY : Continuous (fun t : CFRealJointNormalInput31 (K:=K) F h => t.1.2) :=
    continuous_snd.comp continuous_fst
  cases eq : cfRealInsertionTag31 F (cfActualRealFaceLabels31 F) v with
  | inl i =>
    let P (t : CFRealJointNormalInput31 (K:=K) F h) :=
      cfRealFactorDirectionalPair31 (cfRealNearInner31 F h) t.1.1 j i
    let C (t : CFRealJointNormalInput31 (K:=K) F h) :=
      cfRealFactorDirectionalPair31 (cfRealNearOuter31 F h) t.1.2 l
        (cfRealOuterMark31 F (cfActualRealFaceLabels31 F))
    have hP : Continuous P := (cfRealActualFactorDirectionPair_continuous31 (K:=K) _ j i).comp hX
    have hC : Continuous C := (cfRealActualFactorDirectionPair_continuous31 (K:=K) _ l _).comp hY
    simp only [cfRealNearDirectionPair31,cfRealInsertPair31,eq,Sum.elim_inl]
    exact cfRealAffinePair_joint_continuous31 (fun t => (C t).1.1) (fun t => t.2.1)
      (fun t => (C t).2.1) (fun t => t.2.2) P
      (continuous_fst.comp (continuous_fst.comp hC)) (continuous_fst.comp continuous_snd)
      (continuous_fst.comp (continuous_snd.comp hC)) (continuous_snd.comp continuous_snd) hP
  | inr i =>
    simp only [cfRealNearDirectionPair31,cfRealInsertPair31,eq,Sum.elim_inr]
    exact (cfRealActualFactorDirectionPair_continuous31 (K:=K) _ l i).comp hY

#print axioms cfRealNearDirectionPair_joint_continuous31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
