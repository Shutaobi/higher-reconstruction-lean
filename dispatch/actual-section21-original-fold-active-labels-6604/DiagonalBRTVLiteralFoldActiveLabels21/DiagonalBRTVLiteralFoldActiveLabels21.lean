import HigherReconstruction.DiagonalBRTVLiteralTreeFactorFixedCoefficient21
import HigherReconstruction.DiagonalBRTVLiteralClosedRetractCoefficientArrows21
import HigherReconstruction.DiagonalSelectedTwExtraction

/-! The literal small object family for one fixed finite roster. Repeated
levels use one label, and no lift of the original inactive levels is
asserted. The field and lifted potential are already fixed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Table.Suffix
universe u v
variable {k : Type u} {I : Type v} [Field k] {L : Subfield k}
  {F : MvPowerSeries I k} {f : LiteralTreeLiftedPotential21 F L}

theorem literalFoldActiveLabels_of_fixedReads21
    (R : Roster) (G : ℤ → Label F) (inactive : ℤ → Label f.val)
    (hD : ∀ i : R.I, ∃ d : Matrix (G (R.level i)).down.size.idx
      (G (R.level i)).down.size.idx (MvPowerSeries I L),
      d.map (MvPowerSeries.map L.subtype) = (G (R.level i)).down.D) :
    ∃ G₀ : ℤ → Label f.val,
      (∀ j : ℤ, (¬ ∃ i : R.I, R.level i = j) → G₀ j = inactive j) ∧
      ∀ i : R.I, ∃ d : LiteralTreeCoefficientFactor21 (G (R.level i)).down L f,
        G₀ (R.level i) = literalTreeChosenFactorLabel21 d := by
  classical
  have active (j : ℤ) (e : ∃ i : R.I, R.level i = j) :
      Nonempty (LiteralTreeCoefficientFactor21 (G j).down L f) := by
    obtain ⟨i,ri⟩ := e
    subst j
    obtain ⟨d,hd⟩ := hD i
    exact ⟨LiteralTreeCoefficientFactor21.of_matrixRead21 d hd⟩
  let G₀ (j : ℤ) : Label f.val := if e : ∃ i : R.I, R.level i = j then
    literalTreeChosenFactorLabel21 (Classical.choice (active j e)) else inactive j
  refine ⟨G₀,?_,?_⟩
  · intro j none
    simp only [G₀,dif_neg none]
  · intro i
    let e : ∃ j : R.I, R.level j = R.level i := ⟨i,rfl⟩
    refine ⟨Classical.choice (active (R.level i) e),?_⟩
    simp only [G₀,dif_pos e]

#print axioms literalFoldActiveLabels_of_fixedReads21
end HigherReconstruction.PointRecovery.Morita.Z2
end
