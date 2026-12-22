import HigherReconstruction.HRMarkedCFRealActualPositiveCollarFaithful31
import Mathlib.Topology.Algebra.Field

/-! Continuous inverse coordinates for the actual original real collar
with nonzero scale: read the same selected anchor/mark, the same inner
normalized vertices and the same two types of surviving outer vertex.
The raw map is unchanged. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical
universe z w
variable {K : Type z} [Field K] [LinearOrder K] [TopologicalSpace K] [IsTopologicalRing K]
variable {X : Type w} [TopologicalSpace X] {b m : ℕ} {G : Codim b m}
variable (F : RealFace G) (h : F.Clean)
set_option maxHeartbeats 1350000

theorem cfRealNearCenterScale_continuous31 :
    Continuous (cfRealNearCenterScale31 (K:=K) F h) := by
  by_cases ha : 0<F.aerials.card
  · simpa only [cfRealNearCenterScale31,dif_pos ha] using
      (continuous_apply (.inl (cfRealNearInnerAerialAnchor31 F ha) : Vertex b m) :
        Continuous (fun p : Vertex b m → K × K => p (.inl (cfRealNearInnerAerialAnchor31 F ha))))
  · have ha₀ : F.aerials.card=0 := by omega
    have ev (k : Fin m) : Continuous (fun p : Vertex b m → K × K => (p (.inr k)).1) :=
      (continuous_apply (.inr k : Vertex b m)).fst
    simpa only [cfRealNearCenterScale31,dif_neg ha] using
      (ev (cfRealGroundCollarLabel31 F h ha₀ 0)).prodMk
        ((ev (cfRealGroundCollarLabel31 F h ha₀ 1)).sub (ev (cfRealGroundCollarLabel31 F h ha₀ 0)))

variable (P : X → (Vertex b m → K × K)) (hP : Continuous P)

include hP in
theorem cfRealNearOuterReadFromParent_continuous31 (v : CFRealOuterVertex31 F) :
    Continuous (fun p => cfRealNearOuterReadPoint31 F (cfRealNearCenterScale31 F h (P p)).1 (P p) v) := by
  cases v with
  | inl i => exact (continuous_apply _).comp hP
  | inr i =>
    unfold cfRealNearOuterReadPoint31
    cases cfRealFaceOuterGroundEquiv31 F i with
    | none => exact ((cfRealNearCenterScale_continuous31 F h).comp hP).fst.prodMk continuous_const
    | some j => exact ((continuous_apply (.inr j.val : Vertex b m)).comp hP).fst.prodMk continuous_const

variable [ContinuousInv₀ K]
include hP in
theorem cfRealNearInnerReadFromParent_continuous31
    (hn : ∀ p, (cfRealNearCenterScale31 F h (P p)).2 ≠ 0) (v : CFRealInnerVertex31 F) :
    Continuous (fun p => cfAffinePointNormalize31 (cfRealNearCenterScale31 F h (P p)).1
      (cfRealNearCenterScale31 F h (P p)).2 (P p (cfRealNearInnerOriginalVertex31 F v))) := by
  have a : Continuous (fun p => P p (cfRealNearInnerOriginalVertex31 F v)) :=
    (continuous_apply _).comp hP
  have s := (cfRealNearCenterScale_continuous31 F h).comp hP
  exact ((a.fst.sub s.fst).div s.snd hn).prodMk (a.snd.div s.snd hn)

#print axioms cfRealNearCenterScale_continuous31
#print axioms cfRealNearOuterReadFromParent_continuous31
#print axioms cfRealNearInnerReadFromParent_continuous31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
