import HigherReconstruction.HRMarkedCFJointPositiveNormalNontrivial31
import HigherReconstruction.HRMarkedCFRealActualJointPrintedLimit31

/-! The genuine positive permitted printed-matrix graph has exactly
the computed normalized matrix at its zero normal fibre over each
actual factor pair. This is existence and uniqueness for a local
graph closure in the existing product topology, without supplying a
continuous lift or the block matrix as a chart field. It is not a
global compactification, integration or Stokes theorem. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [OrderClosedTopology K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 165000

abbrev CFRealActualPrintedGraphCarrier31 :=
  CFRealJointNormalInput31 (K:=K) F h × Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K

def cfRealActualJointPrintedGraph31 : Set (CFRealActualPrintedGraphCarrier31 (K:=K) F h) :=
  {p | (0<p.1.2.1 ∧ cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      p.1.1.1 p.1.1.2 (cfRealExactGroundMark31 F) p.1.2.1) ∧
    p.2 = cfRealActualJointPrinted31 F h p.1}

omit [ContinuousInv₀ K] in
theorem cfRealActualJointPrintedGraph_eventually31
    (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K)) :
    ∀ᶠ t in cfRealActualJointPositive31 F h x y,
      (t,cfRealActualJointPrinted31 F h t) ∈ cfRealActualJointPrintedGraph31 F h := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
  let Z := CFRealJointNormalInput31 (K:=K) F h
  let w : Z := ((x,y),(0,0))
  have hgap : ∀ᶠ t in cfRealActualJointPositive31 F h x y,
      cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
        t.1.1 t.1.2 (cfRealExactGroundMark31 F) t.2.1 :=
    (cfRealActualNearGaps_eventually31 F h x y).filter_mono nhdsWithin_le_nhds
  filter_upwards [hgap,self_mem_nhdsWithin (a := w) (s := {t : Z | 0<t.2.1})] with t hg ht
  exact ⟨⟨ht,hg⟩,rfl⟩

section Existence
variable [OrderTopology K] [DenselyOrdered K] [NoMinOrder K]

theorem cfRealActualJointPrintedGraph_zero_mem31
    (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K)) :
    letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
    letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
    letI : TopologicalSpace (Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K) :=
      cfEntrywiseMatrixTopology31 (CFRealActualNearAxis31 F h) K
    (((x,y),(0,0)),cfRealActualNormalizedBoundaryRows31 F (cfActualRealFaceLabels31 F) h x y) ∈
      closure (cfRealActualJointPrintedGraph31 (K:=K) F h) := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
  letI : TopologicalSpace (Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K) :=
    cfEntrywiseMatrixTopology31 (CFRealActualNearAxis31 F h) K
  let w : CFRealJointNormalInput31 (K:=K) F h := ((x,y),(0,0))
  let L := cfRealActualJointPositive31 F h x y
  letI : L.NeBot := cfRealActualJointPositive_neBot31 F h x y
  have hi : Filter.Tendsto id L (𝓝 w) := Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := hi.prodMk_nhds (cfRealActualJointPrinted_tendsto31 F h x y)
  apply mem_closure_iff_nhds.mpr
  intro U hU
  have ht : ∀ᶠ t in L, (t,cfRealActualJointPrinted31 F h t) ∈ U := hlim.eventually_mem hU
  have hg := cfRealActualJointPrintedGraph_eventually31 F h x y
  obtain ⟨t,hU',hG'⟩ := (ht.and hg).exists
  exact ⟨(t,cfRealActualJointPrinted31 F h t),hU',hG'⟩

end Existence

section Uniqueness
variable [T2Space K]

theorem cfRealActualJointPrintedGraph_zero_unique31
    (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
    (W : Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K)
    (hW : letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
      letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
        cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
      letI : TopologicalSpace (Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K) :=
        cfEntrywiseMatrixTopology31 (CFRealActualNearAxis31 F h) K
      (((x,y),(0,0)),W) ∈ closure (cfRealActualJointPrintedGraph31 (K:=K) F h)) :
    W = cfRealActualNormalizedBoundaryRows31 F (cfActualRealFaceLabels31 F) h x y := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
  letI : TopologicalSpace (Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K) :=
    cfEntrywiseMatrixTopology31 (CFRealActualNearAxis31 F h) K
  let Z := CFRealJointNormalInput31 (K:=K) F h
  let P := CFRealActualPrintedGraphCarrier31 (K:=K) F h
  let w : Z := ((x,y),(0,0))
  let S := cfRealActualJointPrintedGraph31 (K:=K) F h
  let L : Filter P := 𝓝[S] (w,W)
  letI : L.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hW
  have hs : ∀ᶠ t in L, t ∈ S := self_mem_nhdsWithin
  have hfst : Filter.Tendsto (Prod.fst : P → Z) L (cfRealActualJointPositive31 F h x y) := by
    change Filter.Tendsto _ L (𝓝 w ⊓ Filter.principal {t : Z | 0<t.2.1})
    have hc : ContinuousAt (Prod.fst : P → Z) (w,W) := continuous_fst.continuousAt
    exact Filter.tendsto_inf.mpr ⟨hc.tendsto.mono_left nhdsWithin_le_nhds,
      Filter.tendsto_principal.mpr (hs.mono (fun _ ht => ht.1.1))⟩
  have hsnd : Filter.Tendsto (Prod.snd : P → _) L (𝓝 W) := by
    have hc : ContinuousAt (Prod.snd : P → _) (w,W) := continuous_snd.continuousAt
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have e : (fun p : P => cfRealActualJointPrinted31 F h p.1) =ᶠ[L] Prod.snd :=
    hs.mono fun _ ht => ht.2.symm
  have hm := ((cfRealActualJointPrinted_tendsto31 F h x y).comp hfst).congr' e
  apply Matrix.ext
  intro i j
  exact tendsto_nhds_unique ((cfEntrywiseMatrixTendsto31 _ _ _).mp hsnd i j)
    ((cfEntrywiseMatrixTendsto31 _ _ _).mp hm i j)

end Uniqueness

#print axioms cfRealActualJointPrintedGraph_eventually31
#print axioms cfRealActualJointPrintedGraph_zero_mem31
#print axioms cfRealActualJointPrintedGraph_zero_unique31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
