import HigherReconstruction.HRMarkedCFRealActualJointMatrixLimit31
import HigherReconstruction.HRMarkedCFPositiveNormalNontrivial31

/-! The actual joint positive normal filter is nontrivial at every
original factor pair. A genuine positive collar position with the
actors fixed meets every neighborhood in the joint parameter space. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [DenselyOrdered K] [NoMinOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

theorem cfRealActualJointPositive_neBot31 (x : (cfRealNearInner31 F h).X (K:=K))
    (y : (cfRealNearOuter31 F h).X (K:=K)) : (cfRealActualJointPositive31 F h x y).NeBot := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
  let Z := CFRealJointNormalInput31 (K:=K) F h
  let w : Z := ((x,y),(0,0))
  let a (t : K × K) : Z := ((x,y),t)
  have ha : Continuous a := continuous_const.prodMk continuous_id
  have hz : ((0,0):K×K) ∈ closure {t : K×K | 0<t.1 ∧ t.1<1} :=
    mem_closure_iff_nhdsWithin_neBot.mpr (cfActualPositiveNormal_neBot31 (1:K) zero_lt_one)
  change (𝓝[{t : Z | 0<t.2.1}] w).NeBot
  apply mem_closure_iff_nhdsWithin_neBot.mp
  apply mem_closure_iff_nhds.mpr
  intro U hU
  have hc : ContinuousAt a ((0,0):K×K) := ha.continuousAt
  have hA : a ⁻¹' U ∈ 𝓝 ((0,0):K×K) := hc.preimage_mem_nhds hU
  obtain ⟨t,htU,ht⟩ := mem_closure_iff_nhds.mp hz (a ⁻¹' U) hA
  exact ⟨a t,htU,ht.1⟩

#print axioms cfRealActualJointPositive_neBot31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
