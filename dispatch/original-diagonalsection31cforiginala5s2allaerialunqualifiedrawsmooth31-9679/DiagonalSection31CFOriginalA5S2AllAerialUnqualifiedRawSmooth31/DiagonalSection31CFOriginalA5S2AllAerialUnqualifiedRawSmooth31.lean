import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedDoubledMixed31
import HigherReconstruction.DiagonalSection31CFOriginalFirstAerialChartOpen31
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The graph-independent doubled positions are actual polynomial
functions of the same inner chart and signed radius. Each old
upper/reflected pair uses precisely the same old aerial index;
the real inside and outside branches use their correct original
positions. There is no use of graph-clean hypotheses. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

private theorem cf31A5OriginalUnqualifiedAerial_contDiff31 {k : WithTop ℕ∞}
    (i : Fin (F.aerials.card-1+1)) :
    ContDiff ℝ k (fun z : CF31A5InnerAmbient31 F => aerial z i) := by
  cases i using Fin.cases with
  | zero => exact contDiff_const
  | succ i =>
    exact (contDiff_apply ℝ ℝ (.inl (i,false) : Slot (F.aerials.card-1) F.grounds.card)).prodMk
      (contDiff_apply ℝ ℝ (.inl (i,true) : Slot (F.aerials.card-1) F.grounds.card))

theorem cf31A5OriginalUnqualifiedRawDoubled_contDiff31 {k : WithTop ℕ∞}
    (i : CFDoubleLabels31 b m) :
    ContDiff ℝ k (fun z : CF31A5PositiveAmbient31 F => cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z i) := by
  let D := CF31A5PositiveAmbient31 F
  have hr : ContDiff ℝ k (Prod.snd : D → ℝ) := contDiff_snd
  have hA (i : Fin (b+1)) : ContDiff ℝ k
      (fun z : D => cf31A5OriginalUnqualifiedParentPoint31 F ha hAll z.1 z.2 (.inl i)) := by
    have hp : ContDiff ℝ k (fun z : D => aerial z.1 (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll i)) :=
      (cf31A5OriginalUnqualifiedAerial_contDiff31 F
        (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll i)).comp contDiff_fst
    simp only [cf31A5OriginalUnqualifiedParentAir_read31 F ha hAll,cfAffinePoint31]
    exact (contDiff_const.add (hr.mul hp.fst)).prodMk (hr.mul hp.snd)
  rcases i with i | (i | i)
  · exact hA i
  · exact (hA i).fst.prodMk ((hA i).snd.neg)
  · by_cases hi : i ∈ F.grounds
    · let j := (cfActualRealFaceLabels31 F).ig.symm ⟨i,hi⟩
      have hx : ContDiff ℝ k (fun z : D => z.1 (.inr j)) :=
        (contDiff_apply ℝ ℝ (.inr j : Slot (F.aerials.card-1) F.grounds.card)).comp contDiff_fst
      change ContDiff ℝ k (fun z : D =>
        ((cf31A5OriginalUnqualifiedParentPoint31 F ha hAll z.1 z.2 (.inr i)).1,0))
      simp only [cf31A5OriginalUnqualifiedParentInsideGround_read31 F ha hAll _ _ i hi]
      exact (contDiff_const.add (hr.mul hx)).prodMk contDiff_const
    · let j : {j : Fin m // j ∉ F.grounds} := ⟨i,hi⟩
      have e : (fun z : D => cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z (.inr (.inr i))) =
          (fun _ : D => (((cfRealExactGroundOutside31 F j).val : ℝ),(0:ℝ))) :=
        funext (fun z => cf31A5OriginalUnqualifiedRawDoubled_outsideRead31 F ha hAll z j)
      rw [e]
      exact contDiff_const

#print axioms cf31A5OriginalUnqualifiedRawDoubled_contDiff31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
