import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedInsertionRows31

/-! The graph-independent all-aerial S₂ insertion preserves the
original ordered real configuration at positive scale exactly
under the cross-block strict gaps. This is the literal old
half-plane configuration condition, not an input that the whole
parent configuration is already admissible. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

def cf31A5OriginalUnqualifiedCrossGaps31 (z : CF31A5PositiveAmbient31 F) : Prop :=
  (∀ (i : Fin F.grounds.card) (j : {j : Fin m // j ∉ F.grounds}),
    j.val.val < F.before →
      ((cfRealExactGroundOutside31 F j).val : ℝ) <
        ((cfRealExactGroundMark31 F).val : ℝ) + z.2*z.1 (.inr i)) ∧
  (∀ (i : Fin F.grounds.card) (j : {j : Fin m // j ∉ F.grounds}),
    F.before+F.grounds.card ≤ j.val.val →
        ((cfRealExactGroundMark31 F).val : ℝ) + z.2*z.1 (.inr i) <
          ((cfRealExactGroundOutside31 F j).val : ℝ))

theorem cf31A5OriginalUnqualifiedCrossGaps_zero31 (x : CF31A5InnerAmbient31 F) :
    cf31A5OriginalUnqualifiedCrossGaps31 F (x,0) := by
  constructor
  · intro i j hj
    have hh := (cfRealExactGroundOutside_before31 F j).mpr hj
    change (cfRealExactGroundOutside31 F j).val < (cfRealExactGroundMark31 F).val at hh
    change ((cfRealExactGroundOutside31 F j).val : ℝ) <
      ((cfRealExactGroundMark31 F).val : ℝ) + (0:ℝ)*x (.inr i)
    rw [zero_mul,add_zero]
    exact Nat.cast_lt.mpr hh
  · intro i j hj
    have hh := (cfRealExactGroundOutside_after31 F j).mpr hj
    change (cfRealExactGroundMark31 F).val < (cfRealExactGroundOutside31 F j).val at hh
    change ((cfRealExactGroundMark31 F).val : ℝ) + (0:ℝ)*x (.inr i) <
      ((cfRealExactGroundOutside31 F j).val : ℝ)
    rw [zero_mul,add_zero]
    exact Nat.cast_lt.mpr hh

theorem cf31A5OriginalUnqualifiedParentGround_ordered31
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card) (r : ℝ) (hr : 0 < r)
    (hg : cf31A5OriginalUnqualifiedCrossGaps31 F (x.val,r)) :
    StrictMono (fun j : Fin m => (cf31A5OriginalUnqualifiedParentPoint31 F ha hAll x.val r (.inr j)).1) := by
  intro i j hij
  change (cf31A5OriginalUnqualifiedParentPoint31 F ha hAll x.val r (.inr i)).1 <
    (cf31A5OriginalUnqualifiedParentPoint31 F ha hAll x.val r (.inr j)).1
  let L := cfActualRealFaceLabels31 F
  have hi_lt : i.val < j.val := hij
  by_cases hi : i ∈ F.grounds
  · by_cases hj : j ∈ F.grounds
    · rw [cf31A5OriginalUnqualifiedParentInsideGround_read31 F ha hAll x.val r i hi,
        cf31A5OriginalUnqualifiedParentInsideGround_read31 F ha hAll x.val r j hj]
      let a : ↥F.grounds := ⟨i,hi⟩
      let b₀ : ↥F.grounds := ⟨j,hj⟩
      let E : Fin F.grounds.card ≃o ↥F.grounds := F.grounds.orderIsoOfFin rfl
      have hl : L.ig.symm a < L.ig.symm b₀ := E.symm.strictMono hij
      exact add_lt_add_left (mul_lt_mul_of_pos_left (x.property.2.2 hl) hr) _
    · rw [cf31A5OriginalUnqualifiedParentInsideGround_read31 F ha hAll x.val r i hi,
        cf31A5OriginalUnqualifiedOutsideGround31 F ha hAll x.val r ⟨j,hj⟩]
      obtain ⟨hil,_⟩ := (F.interval i).mp hi
      have hj' : F.before+F.grounds.card ≤ j.val := by
        by_contra! hj'
        exact hj ((F.interval j).mpr ⟨by omega,hj'⟩)
      exact hg.2 (L.ig.symm ⟨i,hi⟩) ⟨j,hj⟩ hj'
  · by_cases hj : j ∈ F.grounds
    · rw [cf31A5OriginalUnqualifiedOutsideGround31 F ha hAll x.val r ⟨i,hi⟩,
        cf31A5OriginalUnqualifiedParentInsideGround_read31 F ha hAll x.val r j hj]
      obtain ⟨_,hju⟩ := (F.interval j).mp hj
      have hi' : i.val < F.before := by
        by_contra! hi'
        exact hi ((F.interval i).mpr ⟨hi',by omega⟩)
      exact hg.1 (L.ig.symm ⟨j,hj⟩) ⟨i,hi⟩ hi'
    · rw [cf31A5OriginalUnqualifiedOutsideGround31 F ha hAll x.val r ⟨i,hi⟩,
        cf31A5OriginalUnqualifiedOutsideGround31 F ha hAll x.val r ⟨j,hj⟩]
      have h := cfRealExactGroundOutside_order31 F (show (⟨i,hi⟩ : {j : Fin m // j ∉ F.grounds}) < ⟨j,hj⟩
        from hij)
      exact Nat.cast_lt.mpr (show (cfRealExactGroundOutside31 F ⟨i,hi⟩).val <
        (cfRealExactGroundOutside31 F ⟨j,hj⟩).val from h)

def cf31A5OriginalUnqualifiedPositiveConfig31
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card) (r : ℝ) (hr : 0 < r)
    (hg : cf31A5OriginalUnqualifiedCrossGaps31 F (x.val,r)) : CFConfPlus31 ℝ b m where
  air i := cf31A5OriginalUnqualifiedParentPoint31 F ha hAll x.val r (.inl i)
  real j := (cf31A5OriginalUnqualifiedParentPoint31 F ha hAll x.val r (.inr j)).1
  positive i := by
    rw [cf31A5OriginalUnqualifiedParentAir_read31 F ha hAll x.val r i]
    exact mul_pos hr (x.property.1 _)
  distinct := by
    intro i j e
    change cf31A5OriginalUnqualifiedParentPoint31 F ha hAll x.val r (.inl i) =
      cf31A5OriginalUnqualifiedParentPoint31 F ha hAll x.val r (.inl j) at e
    rw [cf31A5OriginalUnqualifiedParentAir_read31 F ha hAll x.val r i,
      cf31A5OriginalUnqualifiedParentAir_read31 F ha hAll x.val r j] at e
    exact cf31A5OriginalUnqualifiedInnerAirIndex_injective31 F ha hAll
      (x.property.2.1 (cfAffinePoint_injective31 _ _ hr.ne' e))
  ordered := cf31A5OriginalUnqualifiedParentGround_ordered31 F ha hAll x r hr hg

#print axioms cf31A5OriginalUnqualifiedCrossGaps_zero31
#print axioms cf31A5OriginalUnqualifiedParentGround_ordered31
#print axioms cf31A5OriginalUnqualifiedPositiveConfig31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
