import HigherReconstruction.HRMarkedCFActualArcRankWordTransport31
import HigherReconstruction.HRMarkedCFActualArcPrefixStateAppend31

/-! At the true inner/outer edge word cut, add the second phase at the
same authentic state reached by the first. No adjacent-order
permutation or factor claim is hidden in this equation. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open scoped Classical
variable {I : Type} [DecidableEq I] {b m : ℕ}

theorem cfActualArcRankWord_append31 (A : Vertex b m → ℕ) (s : Axis b I → ℕ) (d : Vertex b m → ℤ)
    (l r : List (CFActualColouredArc31 b m I)) :
    cfActualArcRankWordPhase31 A s d (l++r) = cfActualArcRankWordPhase31 A s d l +
      cfActualArcRankWordPhase31 A (cfActualArcStockAfter31 s l) (cfActualArcBodyAfter31 d l) r := by
  induction l generalizing s d with
  | nil => rw [List.nil_append,cfActualArcRankWordPhase31,cfActualArcStockAfter31,cfActualArcBodyAfter31,zero_add]
  | cons a l ih =>
    rw [List.cons_append,cfActualArcRankWordPhase31,cfActualArcRankWordPhase31,
      cfActualArcStockAfter31,cfActualArcBodyAfter31,ih]
    exact (add_assoc _ _ _).symm

#print axioms cfActualArcRankWord_append31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
