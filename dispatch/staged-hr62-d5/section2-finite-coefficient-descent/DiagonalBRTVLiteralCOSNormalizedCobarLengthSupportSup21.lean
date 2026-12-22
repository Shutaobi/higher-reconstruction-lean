import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthFiltration21

/-! Monotonicity and the actual supremum of the finite clean support.
No differential preservation or auxiliary word model is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

theorem normalizedCobLengthAtMost_mono21 {n m : ℕ} (h : n ≤ m) :
    normalizedCobLengthAtMost21 k u n ≤ normalizedCobLengthAtMost21 k u m := by
  intro x hx
  apply (mem_normalizedCobLengthAtMost21 u m x).mpr
  intro w hw
  exact ((mem_normalizedCobLengthAtMost21 u n x).mp hx w hw).trans h

theorem normalizedCobLengthAtMost_supportSup21 (x : NormalizedBlockAlgebra21 k u) :
    x ∈ normalizedCobLengthAtMost21 k u
      ((normalizedCobCleanWordCoordinates21 k u x).support.sup (normalizedCobCleanLetterLength21 u)) := by
  apply (mem_normalizedCobLengthAtMost21 u _ x).mpr
  intro w hw
  exact Finset.le_sup hw

#print axioms normalizedCobLengthAtMost_mono21
#print axioms normalizedCobLengthAtMost_supportSup21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
