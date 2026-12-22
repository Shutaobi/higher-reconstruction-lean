import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialVariableOuterInsertion31
import Batteries.Tactic.OpenPrivate

/-! The actual ordered positive collar with moving outer ground sites.
This retains the two gaps on each side (when present) and also applies
when the clustered ground block is empty. It produces the literal
original parent configuration, not an assumed admissibility witness. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

open private cf31A5OriginalVariableOuterPoint_outside31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialVariableOuterInsertion31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

private theorem cf31A5OriginalVariableOuterAir_read31
    (y : Fin (m-F.grounds.card+1) → ℝ) (x : CF31A5InnerAmbient31 F) (r : ℝ)
    (i : Fin (b+1)) :
    cf31A5OriginalVariableOuterPoint31 F ha hAll y x r (.inl i) =
      cfAffinePoint31 (y (cfRealExactGroundMark31 F)) r
        (aerial x (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll i)) := by
  have hi : i ∈ F.aerials := by rw [hAll]; exact Finset.mem_univ _
  change inside F.aerials F.grounds (.inl i) at hi
  unfold cf31A5OriginalVariableOuterPoint31 cfRealInsertPair31
  simp only [cfRealInsertionTag31,dif_pos hi,Sum.elim_inl]
  rfl

private theorem cf31A5OriginalVariableOuterInsideGround_read31
    (y : Fin (m-F.grounds.card+1) → ℝ) (x : CF31A5InnerAmbient31 F) (r : ℝ)
    (i : Fin m) (hi : i ∈ F.grounds) :
    cf31A5OriginalVariableOuterPoint31 F ha hAll y x r (.inr i) =
      (y (cfRealExactGroundMark31 F) +
        r*x (.inr ((cfActualRealFaceLabels31 F).ig.symm ⟨i,hi⟩)),0) := by
  have hI : inside F.aerials F.grounds (.inr i) := hi
  unfold cf31A5OriginalVariableOuterPoint31 cfRealInsertPair31
  simp only [cfRealInsertionTag31,dif_pos hI,Sum.elim_inl]
  change cfAffinePoint31 (y (cfRealExactGroundMark31 F)) r
    (x (.inr ((cfActualRealFaceLabels31 F).ig.symm ⟨i,hi⟩)),0) = _
  simp only [cfAffinePoint31,mul_zero]

def cf31A5OriginalVariableOuterCrossGaps31
    (y : Fin (m-F.grounds.card+1) → ℝ) (z : CF31A5PositiveAmbient31 F) : Prop :=
  (∀ (i : Fin F.grounds.card) (j : {j : Fin m // j ∉ F.grounds}),
    j.val.val < F.before →
      y (cfRealExactGroundOutside31 F j) <
        y (cfRealExactGroundMark31 F) + z.2*z.1 (.inr i)) ∧
  (∀ (i : Fin F.grounds.card) (j : {j : Fin m // j ∉ F.grounds}),
    F.before+F.grounds.card ≤ j.val.val →
        y (cfRealExactGroundMark31 F) + z.2*z.1 (.inr i) <
        y (cfRealExactGroundOutside31 F j))

theorem cf31A5OriginalVariableOuterCrossGaps_zero31
    (y : Fin (m-F.grounds.card+1) → ℝ) (hy : StrictMono y)
    (x : CF31A5InnerAmbient31 F) :
    cf31A5OriginalVariableOuterCrossGaps31 F y (x,0) := by
  constructor
  · intro i j hj
    change y (cfRealExactGroundOutside31 F j) <
      y (cfRealExactGroundMark31 F) + (0:ℝ)*x (.inr i)
    rw [zero_mul,add_zero]
    exact hy ((cfRealExactGroundOutside_before31 F j).mpr hj)
  · intro i j hj
    change y (cfRealExactGroundMark31 F) + (0:ℝ)*x (.inr i) <
      y (cfRealExactGroundOutside31 F j)
    rw [zero_mul,add_zero]
    exact hy ((cfRealExactGroundOutside_after31 F j).mpr hj)

theorem cf31A5OriginalVariableOuterParentGround_ordered31
    (y : Fin (m-F.grounds.card+1) → ℝ) (hy : StrictMono y)
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card) (r : ℝ) (hr : 0 < r)
    (hg : cf31A5OriginalVariableOuterCrossGaps31 F y (x.val,r)) :
    StrictMono (fun j : Fin m => (cf31A5OriginalVariableOuterPoint31 F ha hAll y x.val r (.inr j)).1) := by
  intro i j hij
  change (cf31A5OriginalVariableOuterPoint31 F ha hAll y x.val r (.inr i)).1 <
    (cf31A5OriginalVariableOuterPoint31 F ha hAll y x.val r (.inr j)).1
  let L := cfActualRealFaceLabels31 F
  have hi_lt : i.val < j.val := hij
  by_cases hi : i ∈ F.grounds
  · by_cases hj : j ∈ F.grounds
    · rw [cf31A5OriginalVariableOuterInsideGround_read31 F ha hAll y x.val r i hi,
        cf31A5OriginalVariableOuterInsideGround_read31 F ha hAll y x.val r j hj]
      let a : ↥F.grounds := ⟨i,hi⟩
      let b₀ : ↥F.grounds := ⟨j,hj⟩
      let E : Fin F.grounds.card ≃o ↥F.grounds := F.grounds.orderIsoOfFin rfl
      have hl : L.ig.symm a < L.ig.symm b₀ := E.symm.strictMono hij
      exact add_lt_add_left (mul_lt_mul_of_pos_left (x.property.2.2 hl) hr) _
    · rw [cf31A5OriginalVariableOuterInsideGround_read31 F ha hAll y x.val r i hi,
        cf31A5OriginalVariableOuterPoint_outside31 F ha hAll y x.val r ⟨j,hj⟩]
      obtain ⟨hil,_⟩ := (F.interval i).mp hi
      have hj' : F.before+F.grounds.card ≤ j.val := by
        by_contra! hj'
        exact hj ((F.interval j).mpr ⟨by omega,hj'⟩)
      exact hg.2 (L.ig.symm ⟨i,hi⟩) ⟨j,hj⟩ hj'
  · by_cases hj : j ∈ F.grounds
    · rw [cf31A5OriginalVariableOuterPoint_outside31 F ha hAll y x.val r ⟨i,hi⟩,
        cf31A5OriginalVariableOuterInsideGround_read31 F ha hAll y x.val r j hj]
      obtain ⟨_,hju⟩ := (F.interval j).mp hj
      have hi' : i.val < F.before := by
        by_contra! hi'
        exact hi ((F.interval i).mpr ⟨hi',by omega⟩)
      exact hg.1 (L.ig.symm ⟨j,hj⟩) ⟨i,hi⟩ hi'
    · rw [cf31A5OriginalVariableOuterPoint_outside31 F ha hAll y x.val r ⟨i,hi⟩,
        cf31A5OriginalVariableOuterPoint_outside31 F ha hAll y x.val r ⟨j,hj⟩]
      exact hy (cfRealExactGroundOutside_order31 F
        (show (⟨i,hi⟩ : {j : Fin m // j ∉ F.grounds}) < ⟨j,hj⟩ from hij))

def cf31A5OriginalVariableOuterPositiveConfig31
    (y : Fin (m-F.grounds.card+1) → ℝ) (hy : StrictMono y)
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card) (r : ℝ) (hr : 0 < r)
    (hg : cf31A5OriginalVariableOuterCrossGaps31 F y (x.val,r)) : CFConfPlus31 ℝ b m where
  air i := cf31A5OriginalVariableOuterPoint31 F ha hAll y x.val r (.inl i)
  real j := (cf31A5OriginalVariableOuterPoint31 F ha hAll y x.val r (.inr j)).1
  positive i := by
    rw [cf31A5OriginalVariableOuterAir_read31 F ha hAll y x.val r i]
    exact mul_pos hr (x.property.1 _)
  distinct := by
    intro i j e
    change cf31A5OriginalVariableOuterPoint31 F ha hAll y x.val r (.inl i) =
      cf31A5OriginalVariableOuterPoint31 F ha hAll y x.val r (.inl j) at e
    rw [cf31A5OriginalVariableOuterAir_read31 F ha hAll y x.val r i,
      cf31A5OriginalVariableOuterAir_read31 F ha hAll y x.val r j] at e
    exact cf31A5OriginalUnqualifiedInnerAirIndex_injective31 F ha hAll
      (x.property.2.1 (cfAffinePoint_injective31 _ _ hr.ne' e))
  ordered := cf31A5OriginalVariableOuterParentGround_ordered31 F ha hAll y hy x r hr hg

theorem cf31A5OriginalVariableOuterPositiveConfig_doubled31
    (y : Fin (m-F.grounds.card+1) → ℝ) (hy : StrictMono y)
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card) (r : ℝ) (hr : 0 < r)
    (hg : cf31A5OriginalVariableOuterCrossGaps31 F y (x.val,r)) :
    cf31DoubleOpenPoint (cf31A5OriginalVariableOuterPositiveConfig31 F ha hAll y hy x r hr hg) =
      cf31A5OriginalVariableOuterDoubled31 F ha hAll y (x.val,r) := by
  funext i
  rcases i with i | (i | i) <;> rfl

#print axioms cf31A5OriginalVariableOuterCrossGaps_zero31
#print axioms cf31A5OriginalVariableOuterParentGround_ordered31
#print axioms cf31A5OriginalVariableOuterPositiveConfig31
#print axioms cf31A5OriginalVariableOuterPositiveConfig_doubled31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
