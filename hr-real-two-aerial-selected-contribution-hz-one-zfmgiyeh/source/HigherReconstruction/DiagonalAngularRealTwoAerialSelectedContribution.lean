import HigherReconstruction.DiagonalAngularRealTwoAerialNormalizedWeight
import HigherReconstruction.DiagonalAngularCFScalarComponent

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial
open MeasureTheory Finset
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open Motion.Stokes.Configuration

theorem unique_two_cycle_top (s : Top 1 0) : s = edges graph := by
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    rcases a with ⟨i,t⟩
    cases t with
    | inr j => exact Fin.elim0 j
    | inl j =>
      have hn := s.property.2 (i, Sum.inl j) ha
      fin_cases i <;> fin_cases j
      · exact (hn rfl).elim
      · exact Finset.mem_image.mpr ⟨axes 0, Finset.mem_univ _, by decide⟩
      · exact Finset.mem_image.mpr ⟨axes 1, Finset.mem_univ _, by decide⟩
      · exact (hn rfl).elim
  · rw [(edges graph).property.1, s.property.1]

theorem frame_two_cycle_determinant (s : Top 1 0) :
    ∃ π : Equiv.Perm (Slot 1 0), ∀ q : Chart ℝ 1 0,
      ((frame s).rows q).det = (Equiv.Perm.sign π : ℤ) * (graph.rows q).det := by
  obtain ⟨t, ⟨π, hs, hd⟩, _⟩ := represented graph
  have e : t = s := (unique_two_cycle_top t).trans (unique_two_cycle_top s).symm
  subst t
  refine ⟨π.symm, fun q => ?_⟩
  have he : (frame s).rows q = Matrix.of (fun i j => (graph.rows q) (π.symm i) j) := by
    ext i j
    change form q (Pi.single j 1) ((frame s).src i) ((frame s).dst i) =
      form q (Pi.single j 1) (graph.src (π.symm i)) (graph.dst (π.symm i))
    simpa only [Equiv.apply_symm_apply] using
      congrArg₂ (form q (Pi.single j 1)) (hs (π.symm i)) (hd (π.symm i))
  rw [he]
  change ((graph.rows q).submatrix π.symm id).det = _
  exact Matrix.det_permute π.symm (graph.rows q)

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

/-- The comparison is confined to the original graph determinant on its exact chart.
No assertion about unrelated graph integrals is taken as input. -/
theorem selected_two_cycle_contribution_zero (P : Palette k I)
    (A : Star.Analytic ℝ k) (o : HigherReconstruction.OddRoof.DiscChart.Weight.Labels I) (j : Fin 2 → HigherReconstruction.OddRoof.DiscChart.Weight.Key I)
    (w : Fin 0 → HigherReconstruction.OddRoof.Taylor.Prism.E P) (s : Top 1 0) (c : Colour 1 0 I)
    (hτ : A.τ = 2 * Real.pi)
    (hchart : A.chart 1 0 (fun q => (graph.rows q.val).det) =
      ∫ q : OpenChart ℝ 1 0, (graph.rows q.val).det ∂actualOpenChartVolume) :
    contribution P o j w (A.volumes 1 0) s c = 0 := by
  have hz : (A.volumes 1 0).weight graph = 0 := by
    change A.scalar (A.chart 1 0 (fun q => (graph.rows q.val).det) /
      A.τ ^ Fintype.card (Slot 1 0)) = 0
    rw [hchart, hτ, actual_rows_L1_and_zero.2, zero_div, map_zero]
  obtain ⟨π, hπ⟩ := frame_two_cycle_determinant s
  have hweight : (A.volumes 1 0).weight (frame s) = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hp | hp
    · have h : (fun q : OpenChart ℝ 1 0 => ((frame s).rows q.val).det) =
          (fun q : OpenChart ℝ 1 0 => (graph.rows q.val).det) := by
        funext q
        simpa only [hp, Units.val_one, Int.cast_one, one_mul] using hπ q.val
      rw [Angle.Measure.weight, h]
      exact hz
    · have h : (fun q : OpenChart ℝ 1 0 => ((frame s).rows q.val).det) =
          -(fun q : OpenChart ℝ 1 0 => (graph.rows q.val).det) := by
        funext q
        simpa only [hp, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
          neg_one_mul, Pi.neg_apply] using hπ q.val
      simp only [Angle.Measure.weight, h] at hz ⊢
      change A.scalar (A.chart 1 0 (-(fun q => (graph.rows q.val).det)) /
        A.τ ^ Fintype.card (Slot 1 0)) = 0
      change A.scalar (A.chart 1 0 (fun q => (graph.rows q.val).det) /
        A.τ ^ Fintype.card (Slot 1 0)) = 0 at hz
      rw [A.negative, neg_div, map_neg, hz, neg_zero]
  simp only [contribution, hweight, zero_mul, zero_smul]

#print axioms unique_two_cycle_top
#print axioms frame_two_cycle_determinant
#print axioms selected_two_cycle_contribution_zero
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial
end
