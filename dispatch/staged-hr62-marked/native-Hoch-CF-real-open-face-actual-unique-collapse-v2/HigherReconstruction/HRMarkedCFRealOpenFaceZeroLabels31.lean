import HigherReconstruction.HRMarkedCFRealActualNearParentPoints31

/-! Read the actual open Type-(a) boundary labels from its literal
zero-scale parent: vanishing aerial height, real point at the
collapsed mark, and real point preceding that mark. The outer
factor remains a genuine configuration, so no residual collision
can supply an extra label at the selected plain face. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

omit [IsStrictOrderedRing K] in
theorem cfRealOpenFaceZeroAir_center31 (i : Fin (b+1)) (hi : i ∈ F.aerials) :
    cfRealNearParentPoint31 F h x y 0 (.inl i) = (cfRealNearCenter31 F h y,0) := by
  rw [cfRealNearParentAir_inner31 F h x y 0 i hi]
  simp [cfAffinePoint31]

omit [IsStrictOrderedRing K] in
theorem cfRealOpenFaceZeroAir_label31 (i : Fin (b+1)) :
    (cfRealNearParentPoint31 F h x y 0 (.inl i)).2 = 0 ↔ i ∈ F.aerials := by
  by_cases hi : i ∈ F.aerials
  · simp [hi,cfRealOpenFaceZeroAir_center31 F h x y i hi]
  · rw [cfRealNearParentAir_outer31 F h x y 0 i hi]
    have hp := cfRealActualFactorAirPositive31 (cfRealNearOuter31 F h) y
      ((cfActualRealFaceLabels31 F).oa.symm ⟨i,hi⟩)
    simp [hi,ne_of_gt hp]

theorem cfRealOpenFaceZeroGround_center31 (i : Fin m) :
    (cfRealNearParentPoint31 F h x y 0 (.inr i)).1 = cfRealNearCenter31 F h y ↔ i ∈ F.grounds := by
  by_cases hi : i ∈ F.grounds
  · simp [hi,cfRealNearParentGround_inner31 F h x y 0 i hi]
  · rw [cfRealNearParentGround_outer31 F h x y 0 i hi]
    let q := cfRealExactGroundOutside31 F ⟨i,hi⟩
    have hn : q ≠ cfRealExactGroundMark31 F := by
      intro e
      have v := congrArg Fin.val e
      rw [cfRealExactGroundMark_rank31] at v
      exact (cfRealExactGroundOutside_rank31 F ⟨i,hi⟩).1 v
    have e : (cfRealFactorPoint31 (cfRealNearOuter31 F h) y (.inr q)).1 ≠ cfRealNearCenter31 F h y :=
      fun he => hn ((cfRealActualFactorGroundIncreasing31 (cfRealNearOuter31 F h) y).injective he)
    exact iff_of_false e hi

theorem cfRealOpenFaceZeroGround_before31 (i : Fin m) :
    (cfRealNearParentPoint31 F h x y 0 (.inr i)).1 < cfRealNearCenter31 F h y ↔ i.val < F.before := by
  by_cases hi : i ∈ F.grounds
  · have e := (cfRealOpenFaceZeroGround_center31 F h x y i).mpr hi
    rw [e]
    exact iff_of_false (lt_irrefl _) (not_lt_of_ge ((F.interval i).mp hi).1)
  · rw [cfRealNearParentGround_outer31 F h x y 0 i hi]
    exact ((cfRealActualFactorGroundIncreasing31 (cfRealNearOuter31 F h) y).lt_iff_lt).trans
      (cfRealExactGroundOutside_before31 F ⟨i,hi⟩)

theorem cfRealOpenFaceZeroGround_collision31 {i j : Fin m} (hij : i ≠ j) :
    (cfRealNearParentPoint31 F h x y 0 (.inr i)).1 =
      (cfRealNearParentPoint31 F h x y 0 (.inr j)).1 ↔ i ∈ F.grounds ∧ j ∈ F.grounds := by
  constructor
  · intro e
    by_cases hi : i ∈ F.grounds
    · exact ⟨hi,(cfRealOpenFaceZeroGround_center31 F h x y j).mp
        (e.symm.trans ((cfRealOpenFaceZeroGround_center31 F h x y i).mpr hi))⟩
    · have hj : j ∉ F.grounds := fun hj => hi ((cfRealOpenFaceZeroGround_center31 F h x y i).mp
        (e.trans ((cfRealOpenFaceZeroGround_center31 F h x y j).mpr hj)))
      rw [cfRealNearParentGround_outer31 F h x y 0 i hi,cfRealNearParentGround_outer31 F h x y 0 j hj] at e
      have v := (cfRealActualFactorGroundIncreasing31 (cfRealNearOuter31 F h) y).injective e
      have w := (cfRealExactGroundOutside_order31 F).injective v
      exact (hij (congrArg (fun a : {a : Fin m // a ∉ F.grounds} => a.val) w)).elim
  · rintro ⟨hi,hj⟩
    exact ((cfRealOpenFaceZeroGround_center31 F h x y i).mpr hi).trans
      (((cfRealOpenFaceZeroGround_center31 F h x y j).mpr hj).symm)

#print axioms cfRealOpenFaceZeroAir_label31
#print axioms cfRealOpenFaceZeroGround_center31
#print axioms cfRealOpenFaceZeroGround_before31
#print axioms cfRealOpenFaceZeroGround_collision31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
