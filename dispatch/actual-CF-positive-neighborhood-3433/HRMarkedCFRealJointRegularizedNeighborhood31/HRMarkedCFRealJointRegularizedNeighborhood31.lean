import HigherReconstruction.HRMarkedCFRealJointRegularizedPair31

/-! Every original direct and reflected squared radius stays
strictly positive on a whole joint neighborhood of the actual
selected zero face. The explicit original rational matrix extends
continuously there, rather than requiring a separate continuous
chart form. This is still only a local statement. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [IsTopologicalRing K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 165000

omit [IsStrictOrderedRing K] in
theorem cfRealActualJointRegularizedPair_continuous31 (i c : CFRealActualNearAxis31 F h) :
    letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
    letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
    Continuous (fun t : CFRealJointNormalInput31 (K:=K) F h =>
      cfRealActualJointRegularizedPair31 F h t i c) := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
  let Z := CFRealJointNormalInput31 (K:=K) F h
  let j := Sum.elim some (fun _ => none) c
  let l := Sum.elim (fun _ => none) some c
  cases i with
  | inl e =>
    let B := cfRealNearInner31 F h
    have hX : Continuous (fun t : Z => t.1.1) := continuous_fst.comp continuous_fst
    exact ((cfRealActualFactorDirectionPair_continuous31 (K:=K) B j (.inl (B.edge e).1)).comp hX).prodMk
      ((cfRealActualFactorDirectionPair_continuous31 (K:=K) B j (B.edge e).2).comp hX)
  | inr e =>
    let a := ((cfRealActualAxes31 F (cfActualRealFaceLabels31 F) h) (.inr e)).val
    exact (cfRealNearDirectionPair_joint_continuous31 (K:=K) F h j l (.inl a.1)).prodMk
      (cfRealNearDirectionPair_joint_continuous31 (K:=K) F h j l a.2)

section Gaps
variable [OrderClosedTopology K]

theorem cfRealActualJointRegularizedRadii_eventually31
    (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K)) :
    letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
    letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
    ∀ᶠ t in 𝓝 (((x,y),(0,0)) : CFRealJointNormalInput31 (K:=K) F h),
      ∀ i j : CFRealActualNearAxis31 F h,
        let p := (cfRealActualJointRegularizedPair31 F h t i j).1
        let q := (cfRealActualJointRegularizedPair31 F h t i j).2
        0 < radius (q.1-p.1) ∧ 0 < radius (q.1-bar p.1) := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
  let Z := CFRealJointNormalInput31 (K:=K) F h
  let w : Z := ((x,y),(0,0))
  have hh (i j : CFRealActualNearAxis31 F h) :
      ∀ᶠ t in 𝓝 w,
        let p := (cfRealActualJointRegularizedPair31 F h t i j).1
        let q := (cfRealActualJointRegularizedPair31 F h t i j).2
        0 < radius (q.1-p.1) ∧ 0 < radius (q.1-bar p.1) := by
    let P (t : Z) := (cfRealActualJointRegularizedPair31 F h t i j).1
    let Q (t : Z) := (cfRealActualJointRegularizedPair31 F h t i j).2
    have hC := cfRealActualJointRegularizedPair_continuous31 (K:=K) F h i j
    have hp : Continuous (fun t : Z => (P t).1) := continuous_fst.comp (continuous_fst.comp hC)
    have hq : Continuous (fun t : Z => (Q t).1) := continuous_fst.comp (continuous_snd.comp hC)
    have hb : Continuous (bar : K × K → K × K) := continuous_fst.prodMk continuous_snd.neg
    have hr : Continuous (radius : K × K → K) := by unfold radius; fun_prop
    have hd := hr.comp (hq.sub hp)
    have he := hr.comp (hq.sub (hb.comp hp))
    have hnp : radius ((Q w).1-(P w).1) ≠ 0 ∧ radius ((Q w).1-bar (P w).1) ≠ 0 :=
      cfRealActualJointRegularized_noPole31 F h x y i j
    have rpos (u : K × K) (hu : radius u ≠ 0) : 0 < radius u :=
      lt_of_le_of_ne (add_nonneg (mul_self_nonneg u.1) (mul_self_nonneg u.2)) hu.symm
    have d : ∀ᶠ t in 𝓝 w, 0<radius ((Q t).1-(P t).1) :=
      (isOpen_lt continuous_const hd).mem_nhds (rpos _ hnp.1)
    have a : ∀ᶠ t in 𝓝 w, 0<radius ((Q t).1-bar (P t).1) :=
      (isOpen_lt continuous_const he).mem_nhds (rpos _ hnp.2)
    exact d.and a
  exact cfEventuallyAllFinite31 _ (fun i => cfEventuallyAllFinite31 _ (hh i))

end Gaps

section Extension
variable [ContinuousInv₀ K]

theorem cfRealActualJointRegularizedMatrix_contAt31
    (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K)) :
    letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
    letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
      cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
    letI : TopologicalSpace (Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K) :=
      cfEntrywiseMatrixTopology31 (CFRealActualNearAxis31 F h) K
    ContinuousAt (cfRealActualJointRegularizedMatrix31 F h) ((x,y),(0,0)) := by
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
  letI : TopologicalSpace (Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K) :=
    cfEntrywiseMatrixTopology31 (CFRealActualNearAxis31 F h) K
  let Z := CFRealJointNormalInput31 (K:=K) F h
  let w : Z := ((x,y),(0,0))
  change Filter.Tendsto (cfRealActualJointRegularizedMatrix31 F h) (𝓝 w)
    (𝓝 (cfRealActualJointRegularizedMatrix31 F h w))
  apply (cfEntrywiseMatrixTendsto31 _ _ _).mpr
  intro i j
  let P (t : Z) := (cfRealActualJointRegularizedPair31 F h t i j).1
  let Q (t : Z) := (cfRealActualJointRegularizedPair31 F h t i j).2
  have hC := cfRealActualJointRegularizedPair_continuous31 (K:=K) F h i j
  exact (cfRealPairAngular_continuousAt31 P Q (continuous_fst.comp hC) (continuous_snd.comp hC) w
    (cfRealActualJointRegularized_noPole31 F h x y i j)).tendsto

end Extension

#print axioms cfRealActualJointRegularizedPair_continuous31
#print axioms cfRealActualJointRegularizedRadii_eventually31
#print axioms cfRealActualJointRegularizedMatrix_contAt31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
