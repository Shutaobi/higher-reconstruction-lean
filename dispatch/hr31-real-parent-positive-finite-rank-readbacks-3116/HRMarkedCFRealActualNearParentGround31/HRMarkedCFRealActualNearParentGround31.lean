import HigherReconstruction.HRMarkedCFRealActualNearParentPoints31

/-! The same actual inserted parent ground order. The mixed cases use
the actual relative rank of the merged point and the genuine strict
gap for this face, not a guessed order of the outer labels. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (x : (cfRealNearInner31 F h).X (K:=K)) (y : (cfRealNearOuter31 F h).X (K:=K))
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 155000

theorem cfRealNearParentGround_increasing31 (s : K) (hs : 0<s)
    (gaps : cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
      x y (cfRealExactGroundMark31 F) s) :
    StrictMono (fun i : Fin m => (cfRealNearParentPoint31 F h x y s (.inr i)).1) := by
  intro i j hij
  change (cfRealNearParentPoint31 F h x y s (.inr i)).1 <
    (cfRealNearParentPoint31 F h x y s (.inr j)).1
  have ij : i.val < j.val := hij
  by_cases hi : i ∈ F.grounds <;> by_cases hj : j ∈ F.grounds
  · rw [cfRealNearParentGround_inner31 F h x y s i hi,cfRealNearParentGround_inner31 F h x y s j hj]
    have hmono : (cfActualRealFaceLabels31 F).ig.symm ⟨i,hi⟩ <
        (cfActualRealFaceLabels31 F).ig.symm ⟨j,hj⟩ := by
      apply lt_of_not_ge
      intro hn
      have hh := (cfActualRealFaceLabels31 F).inner_order.monotone hn
      simp only [Equiv.apply_symm_apply] at hh
      exact (not_le_of_gt hij) hh
    exact add_lt_add_left (mul_lt_mul_of_pos_left (cfRealActualFactorGroundIncreasing31 _ x hmono) hs) _
  · rw [cfRealNearParentGround_inner31 F h x y s i hi,cfRealNearParentGround_outer31 F h x y s j hj]
    have hb := (F.interval i).mp hi
    have he : ¬ (F.before ≤ j.val ∧ j.val < F.before+F.grounds.card) :=
      fun k => hj ((F.interval j).mpr k)
    exact gaps.2.2 _ _ ((cfRealExactGroundOutside_after31 F ⟨j,hj⟩).mpr
      (show F.before+F.grounds.card ≤ j.val from by omega))
  · rw [cfRealNearParentGround_outer31 F h x y s i hi,cfRealNearParentGround_inner31 F h x y s j hj]
    have hb := (F.interval j).mp hj
    have he : ¬ (F.before ≤ i.val ∧ i.val < F.before+F.grounds.card) :=
      fun k => hi ((F.interval i).mpr k)
    exact gaps.2.1 _ _ ((cfRealExactGroundOutside_before31 F ⟨i,hi⟩).mpr
      (show i.val < F.before from by omega))
  · rw [cfRealNearParentGround_outer31 F h x y s i hi,cfRealNearParentGround_outer31 F h x y s j hj]
    have hsub : (⟨i,hi⟩ : {v : Fin m // v ∉ F.grounds}) < ⟨j,hj⟩ := hij
    exact cfRealActualFactorGroundIncreasing31 _ y (cfRealExactGroundOutside_order31 F hsub)

#print axioms cfRealNearParentGround_increasing31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
