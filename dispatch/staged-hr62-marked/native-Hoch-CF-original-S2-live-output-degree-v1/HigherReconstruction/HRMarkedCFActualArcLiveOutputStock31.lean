import HigherReconstruction.HRMarkedCFActualArcStockWord31

/-! A live actual coefficient has no residual source stock at its
output. Thus its total graded vertex data are exactly its body
degrees, not body degrees plus unconsumed dual symbols. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open scoped Classical
variable {I : Type} [DecidableEq I] {b m : ℕ}

theorem cfActualArcStockAfter_zero31 [Fintype I] (s : Axis b I → ℕ)
    (l : List (CFActualColouredArc31 b m I)) (live : consume s (cfActualArcSites31 l) ≠ 0) :
    cfActualArcStockAfter31 s l = 0 := by
  induction l generalizing s with
  | nil =>
    change s=0
    by_contra hs
    exact live (by simp [cfActualArcSites31,consume,hs])
  | cons a l ih =>
    exact ih _ (cfActualArcConsumeSuffix_live31 s [a] l live)

omit [DecidableEq I] in
theorem cfActualArcTotal_zero31 (d : Vertex b m → ℤ) :
    total (0 : Axis b I → ℕ) d = d := by
  funext v
  cases v <;> simp [total,duals]

theorem cfActualArcLiveTotalOutput31 [Fintype I] (s : Axis b I → ℕ) (d : Vertex b m → ℤ)
    (l : List (CFActualColouredArc31 b m I)) (live : consume s (cfActualArcSites31 l) ≠ 0) :
    total (cfActualArcStockAfter31 s l) (cfActualArcBodyAfter31 d l) =
      cfActualArcBodyAfter31 d l := by
  rw [cfActualArcStockAfter_zero31 s l live,cfActualArcTotal_zero31]

#print axioms cfActualArcStockAfter_zero31
#print axioms cfActualArcTotal_zero31
#print axioms cfActualArcLiveTotalOutput31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
