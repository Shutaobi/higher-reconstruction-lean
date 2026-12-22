import HigherReconstruction.PeifferCountMatrix

/-! The coefficient cover for a fixed rectangular matrix, without
re-indexing either of its two bases. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Cover
universe u v w z
variable {k : Type u} {I : Type v} {A : Type w} {B : Type z} [Field k] [Finite I]
variable [Countable A] [Countable B]

theorem rectangularMatrix21 (x : Matrix A B (MvPowerSeries I k)) :
    Cover (fun L : Subfield k => ∃ y : Matrix A B (MvPowerSeries I L),
      y.map (MvPowerSeries.map L.subtype) = x) := by
  refine imp (together (X:=A × B) (Q:=fun L ij y => MvPowerSeries.map L.subtype y = x ij.1 ij.2)
    (fun ij => series (x ij.1 ij.2))) ?_
  rintro L ⟨y,hy⟩
  exact ⟨fun i j => y (i,j),Matrix.ext fun i j => hy (i,j)⟩

#print axioms rectangularMatrix21
end HigherReconstruction.ContactDescent.Small.Cover
end
