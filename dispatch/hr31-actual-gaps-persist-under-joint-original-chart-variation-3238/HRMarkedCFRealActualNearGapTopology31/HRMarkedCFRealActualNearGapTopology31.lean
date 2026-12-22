import HigherReconstruction.HRMarkedCFRealActualNearChartJointTopology31
import Mathlib.Topology.Order.Basic

/-! An actual neighborhood for the near-real chart, not just pointwise
small scales with the factors frozen. All air/ground gaps are strict
and depend continuously on the two genuine factor charts and scale. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical
universe z u v
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [OrderClosedTopology K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 165000

theorem cfEventuallyAllFinite31 {I : Type u} [Fintype I] {X : Type v} {L : Filter X}
    (P : I → X → Prop) (hs : ∀ i, ∀ᶠ t in L, P i t) :
    ∀ᶠ t in L, ∀ i, P i t := by
  classical
  have p (s : Finset I) : ∀ᶠ t in L, ∀ i ∈ s, P i t := by
    induction s using Finset.induction_on with
    | empty => exact Filter.Eventually.of_forall (fun _ i hi => (Finset.notMem_empty i hi).elim)
    | @insert j s _hj ih =>
      filter_upwards [hs j,ih] with t ht hu i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact ht
      · exact hu i hi
  filter_upwards [p Finset.univ] with t ht i
  exact ht i (Finset.mem_univ i)

theorem cfRealActualNearGaps_eventually31 (x : (cfRealNearInner31 F h).X (K:=K))
    (y : (cfRealNearOuter31 F h).X (K:=K)) :
    letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
    letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
    ∀ᶠ t in 𝓝 (((x,y),(0,0)) : CFRealJointNormalInput31 (K:=K) F h),
      cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h) t.1.1 t.1.2
        (cfRealExactGroundMark31 F) t.2.1 := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
  let T := CFRealJointNormalInput31 (K:=K) F h
  let w : T := ((x,y),(0,0))
  let q := cfRealExactGroundMark31 F
  let P (v : CFRealInnerVertex31 F) (t : T) := cfRealFactorPoint31 (cfRealNearInner31 F h) t.1.1 v
  let Q (v : CFRealOuterVertex31 F) (t : T) := cfRealFactorPoint31 (cfRealNearOuter31 F h) t.1.2 v
  have hx : Continuous (fun t : T => t.1.1) := continuous_fst.comp continuous_fst
  have hy : Continuous (fun t : T => t.1.2) := continuous_snd.comp continuous_fst
  have hz : Continuous (fun t : T => t.2.1) := continuous_fst.comp continuous_snd
  have hp (v : CFRealInnerVertex31 F) : Continuous (P v) :=
    (cfRealActualFactorPoint_continuous31 (K:=K) _ v).comp hx
  have hq (v : CFRealOuterVertex31 F) : Continuous (Q v) :=
    (cfRealActualFactorPoint_continuous31 (K:=K) _ v).comp hy
  let shift (i : Fin F.grounds.card) (t : T) := (Q (.inr q) t).1+t.2.1*(P (.inr i) t).1
  have hshift (i : Fin F.grounds.card) : Continuous (shift i) :=
    (continuous_fst.comp (hq (.inr q))).add (hz.mul (continuous_fst.comp (hp (.inr i))))
  have air (i : Fin F.aerials.card × Fin (b+1-F.aerials.card)) :
      ∀ᶠ t in 𝓝 w, t.2.1*(P (.inl i.1) t).2 < (Q (.inl i.2) t).2 := by
    apply (isOpen_lt (hz.mul (continuous_snd.comp (hp (.inl i.1)))) (continuous_snd.comp (hq (.inl i.2)))).mem_nhds
    change 0*(cfRealFactorPoint31 (cfRealNearInner31 F h) x (.inl i.1)).2 <
      (cfRealFactorPoint31 (cfRealNearOuter31 F h) y (.inl i.2)).2
    rw [zero_mul]
    exact cfRealActualFactorAirPositive31 (cfRealNearOuter31 F h) y i.2
  have bef (i : Fin F.grounds.card × {j : Fin (m-F.grounds.card+1) // j < q}) :
      ∀ᶠ t in 𝓝 w, (Q (.inr i.2.val) t).1 < shift i.1 t := by
    apply (isOpen_lt (continuous_fst.comp (hq (.inr i.2.val))) (hshift i.1)).mem_nhds
    change (cfRealFactorPoint31 (cfRealNearOuter31 F h) y (.inr i.2.val)).1 <
      (cfRealFactorPoint31 (cfRealNearOuter31 F h) y (.inr q)).1 +
        0*(cfRealFactorPoint31 (cfRealNearInner31 F h) x (.inr i.1)).1
    rw [zero_mul,add_zero]
    exact cfRealActualFactorGroundIncreasing31 _ y i.2.property
  have aft (i : Fin F.grounds.card × {j : Fin (m-F.grounds.card+1) // q < j}) :
      ∀ᶠ t in 𝓝 w, shift i.1 t < (Q (.inr i.2.val) t).1 := by
    apply (isOpen_lt (hshift i.1) (continuous_fst.comp (hq (.inr i.2.val)))).mem_nhds
    change (cfRealFactorPoint31 (cfRealNearOuter31 F h) y (.inr q)).1 +
        0*(cfRealFactorPoint31 (cfRealNearInner31 F h) x (.inr i.1)).1 <
      (cfRealFactorPoint31 (cfRealNearOuter31 F h) y (.inr i.2.val)).1
    rw [zero_mul,add_zero]
    exact cfRealActualFactorGroundIncreasing31 _ y i.2.property
  filter_upwards [cfEventuallyAllFinite31 _ air,cfEventuallyAllFinite31 _ bef,
    cfEventuallyAllFinite31 _ aft] with t ha hb hc
  exact ⟨fun i j => ha (i,j),fun i j hj => hb (i,⟨j,hj⟩),fun i j hj => hc (i,⟨j,hj⟩)⟩

#print axioms cfEventuallyAllFinite31
#print axioms cfRealActualNearGaps_eventually31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
