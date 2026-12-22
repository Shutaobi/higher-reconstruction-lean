import HigherReconstruction.DiagonalSection31ActualRealPrintedA8Weight31
import HigherReconstruction.DiagonalSection31CFActualOpenA8IntegrableRead31
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real

/-! The exceptional zero-dimensional A.8 case on the native carrier.
The first aerial point is already i, there are no other labels or
coordinates, and the empty actual product measure gives mass one.
No positive-dimensional integration theorem is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory

private instance cf31A8EmptySlots : IsEmpty (Slot 0 0) :=
  ⟨fun i => match i with
    | .inl j => Fin.elim0 j.1
    | .inr j => Fin.elim0 j⟩

theorem cf31OriginalA8_zeroDimChartDomain31 :
    actualRealChartDomain31 0 0 = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    change (∀ i : Fin 1, 0 < (aerial x i).2) ∧ Function.Injective (aerial x) ∧
      StrictMono (fun j : Fin 0 => x (.inr j))
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [Subsingleton.elim i 0]
      exact zero_lt_one
    · intro i j _
      exact Subsingleton.elim i j
    · intro i
      exact Fin.elim0 i

theorem cf31OriginalA8_zeroDimVolume31 :
    actualRealSlotVolume31 0 0 Set.univ = 1 := by
  change (Measure.pi (fun _ : Slot 0 0 => (volume : Measure ℝ))) Set.univ = 1
  exact Measure.pi_empty_univ _

theorem cf31OriginalA8_zeroDimGraphWeight31 (G : Graph 0 0) :
    (actualRealAnalytic31.volumes 0 0).weight G = 1 := by
  have h : cf31AmbientNormalizedA8 G = fun _ : Chart ℝ 0 0 => 1 := by
    funext x
    unfold cf31AmbientNormalizedA8 Matrix.det
    have hperm : Subsingleton (Equiv.Perm (Slot 0 0)) := by
      constructor
      intro σ τ
      apply Equiv.ext
      intro i
      exact isEmptyElim i
    letI : Subsingleton (Equiv.Perm (Slot 0 0)) := hperm
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Slot 0 0))]
    · simp
    · intro σ _ hσ
      exact (hσ (Subsingleton.elim _ _)).elim
    · intro hσ
      exact (hσ (Finset.mem_univ _)).elim
  calc
    _ = ∫ x in actualRealChartDomain31 0 0, cf31AmbientNormalizedA8 G x
          ∂(actualRealSlotVolume31 0 0) :=
      (actualRealAnalytic_printedA8Weight31 G).trans (by
        have e := actualRealChartIntegral_eq_setIntegral31 0 0 (cf31AmbientNormalizedA8 G)
        exact e)
    _ = 1 := by
      rw [h, cf31OriginalA8_zeroDimChartDomain31, Measure.restrict_univ, integral_const,
        measureReal_def, cf31OriginalA8_zeroDimVolume31]
      simp

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_zeroDimChartDomain31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_zeroDimVolume31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8_zeroDimGraphWeight31
