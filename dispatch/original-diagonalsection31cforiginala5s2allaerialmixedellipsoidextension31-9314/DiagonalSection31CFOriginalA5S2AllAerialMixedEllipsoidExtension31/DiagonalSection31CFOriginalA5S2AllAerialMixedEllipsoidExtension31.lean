import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialDoubledEndpoint31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWOpenEllipsoidRawRead31
import HigherReconstruction.HRMarkedCFRealActualNearChartJointTopology31
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Actual compact-limit ingredient for the original all-aerial S₂
collar with the outer two-ground point. If a retained subset meets
both the real cluster and the retained outside label, its raw
Euclidean radius is nonzero at zero scale. Hence its actual
ellipsoid coordinate extends to the true collapsed raw
representative. There is no smooth compact atlas or Stokes claim. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical BigOperators

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (x : (cfRealNearInner31 F h).X (K:=ℝ)) (y : (cfRealNearOuter31 F h).X (K:=ℝ))

private theorem cf31A5AllAerialRawDoubledCollar_continuous31
    (i : CFDoubleLabels31 b m) :
    Continuous (fun r : ℝ => cf31A5AllAerialRawDoubledCollar31 F h x y r i) := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=ℝ)) :=
    cfRealActualFactorTopology31 (K:=ℝ) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=ℝ)) :=
    cfRealActualFactorTopology31 (K:=ℝ) (cfRealNearOuter31 F h)
  let J := CFRealJointNormalInput31 (K:=ℝ) F h
  let p (r : ℝ) : J := ((x,y),(r,0))
  have hp : Continuous p := continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have Jread (v : Vertex b m) : Continuous (fun r : ℝ => cfRealNearParentPoint31 F h x y r v) := by
    have d := ((cfRealNearDirectionPair_joint_continuous31 (K:=ℝ) F h none none v).comp hp).fst
    have e : (fun r : ℝ =>
        (cfRealNearDirectionPair31 F h (p r).1.1 (p r).1.2 (p r).2.1 (p r).2.2 none none v).1) =
          fun r => cfRealNearParentPoint31 F h x y r v :=
      funext fun r => cfRealNearDirectionPair_point31 F h x y r 0 none none v
    rw [← e]
    exact d
  rcases i with i | (i | i)
  · exact Jread (.inl i)
  · change Continuous (fun r : ℝ =>
      ((cfRealNearParentPoint31 F h x y r (.inl i)).1,
        -(cfRealNearParentPoint31 F h x y r (.inl i)).2))
    exact (Jread (.inl i)).fst.prodMk (Jread (.inl i)).snd.neg
  · change Continuous (fun r : ℝ => ((cfRealNearParentPoint31 F h x y r (.inr i)).1,0))
    exact (Jread (.inr i)).fst.prodMk continuous_const

def cf31A5AllAerialMixedEllipsoidExtension31
    (S : CF31ARRTWRetainedSubset31 b m) (i : ↥S.val) (r : ℝ) : ℝ × ℝ :=
  cf31ARRTWClusterShape31 S.val (cf31A5AllAerialRawDoubledCollar31 F h x y r) i.val

theorem cf31A5AllAerialMixedEllipsoidExtension_continuousAtZero31
    (hAll : F.aerials = Finset.univ) (S : CF31ARRTWRetainedSubset31 b m)
    (i : ↥S.val) (hi : cf31A5AllAerialCollarClusterLabel31 F i.val)
    (j : {j : Fin m // j ∉ F.grounds}) (hj : .inr (.inr j.val) ∈ S.val) (k : ↥S.val) :
    ContinuousAt (cf31A5AllAerialMixedEllipsoidExtension31 F h x y S k) (0 : ℝ) := by
  let v := cf31A5AllAerialRawDoubledCollar31 F h x y
  let c (r : ℝ) := cf31ARRTWClusterCenter31 S.val (v r)
  let d (i : CFDoubleLabels31 b m) (r : ℝ) := v r i - c r
  let η (r : ℝ) := cf31ARRTWClusterRadius31 S.val (v r)
  have hv (i : CFDoubleLabels31 b m) : Continuous (fun r : ℝ => v r i) :=
    cf31A5AllAerialRawDoubledCollar_continuous31 F h x y i
  have hc₁ : Continuous (fun r : ℝ => (c r).1) :=
    (continuous_finset_sum S.val (fun i _ => (hv i).fst)).div_const (S.val.card : ℝ)
  have hc₂ : Continuous (fun r : ℝ => (c r).2) :=
    (continuous_finset_sum S.val (fun i _ => (hv i).snd)).div_const (S.val.card : ℝ)
  have hc : Continuous c := hc₁.prodMk hc₂
  have hd (i : CFDoubleLabels31 b m) : Continuous (d i) := (hv i).sub hc
  have hη : Continuous η := Real.continuous_sqrt.comp
    (continuous_finset_sum S.val (fun i _ => ((hd i).fst.pow 2).add ((hd i).snd.pow 2)))
  have hη₀ : 0 < η 0 := cf31A5AllAerialRawDoubledCollar_zeroMixedRadius31 F h x y hAll S i hi j hj
  have hA : ContinuousAt (fun r : ℝ => (d k.val r).1 / η r) 0 :=
    (hd k.val).fst.continuousAt.div hη.continuousAt hη₀.ne'
  have hB : ContinuousAt (fun r : ℝ => (d k.val r).2 / η r) 0 :=
    (hd k.val).snd.continuousAt.div hη.continuousAt hη₀.ne'
  have eq : cf31A5AllAerialMixedEllipsoidExtension31 F h x y S k =
      fun r => ((d k.val r).1 / η r,(d k.val r).2 / η r) := by
    funext r
    apply Prod.ext
    · change (η r)⁻¹*(d k.val r).1 = (d k.val r).1 / η r
      exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
    · change (η r)⁻¹*(d k.val r).2 = (d k.val r).2 / η r
      exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  rw [eq]
  exact hA.prodMk hB

theorem cf31A5AllAerialMixedEllipsoidExtension_openRead31
    (S : CF31ARRTWRetainedSubset31 b m) (k : ↥S.val) (r : ℝ) (hr : 0 < r)
    (gaps : cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      x y (cfRealExactGroundMark31 F) r) :
    cf31A5AllAerialMixedEllipsoidExtension31 F h x y S k r =
      (cf31ARRTWOpenEllipsoid31 (cfRealActualNearConfig31 F h x y r hr gaps) S).val k := by
  unfold cf31A5AllAerialMixedEllipsoidExtension31
  rw [cf31A5AllAerialRawDoubledCollar_positive31 F h x y r hr gaps]
  exact (cf31ARRTWOpenEllipsoid_rawRead31 (cfRealActualNearConfig31 F h x y r hr gaps) S k).symm

#print axioms cf31A5AllAerialMixedEllipsoidExtension_continuousAtZero31
#print axioms cf31A5AllAerialMixedEllipsoidExtension_openRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
