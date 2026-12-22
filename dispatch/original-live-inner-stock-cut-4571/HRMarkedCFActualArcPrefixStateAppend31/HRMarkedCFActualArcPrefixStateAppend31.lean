import HigherReconstruction.HRMarkedCFActualArcLiveOutputStock31

/-! The true τ state splits only at a literal ordered prefix.
Sources not touched by that prefix retain their exact original
stock, and untouched targets their exact original body degree. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open scoped Classical
variable {I : Type} {b m : ℕ}

theorem cfActualArcBodyAfter_append31 (d : Vertex b m → ℤ)
    (l r : List (CFActualColouredArc31 b m I)) :
    cfActualArcBodyAfter31 d (l++r) = cfActualArcBodyAfter31 (cfActualArcBodyAfter31 d l) r := by
  induction l generalizing d with
  | nil => rfl
  | cons a l ih => exact ih (cfActualArcBody31 a.1 a.2 d)

theorem cfActualArcBodyAfter_untouched31 (d : Vertex b m → ℤ)
    (l : List (CFActualColouredArc31 b m I)) (v : Vertex b m) (h : ∀ a∈l, a.1.2≠v) :
    cfActualArcBodyAfter31 d l v = d v := by
  induction l generalizing d with
  | nil => rfl
  | cons a l ih =>
    change cfActualArcBodyAfter31 (cfActualArcBody31 a.1 a.2 d) l v = d v
    rw [ih _ (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    simp only [cfActualArcBody31,if_neg (h a List.mem_cons_self),sub_zero]

variable [DecidableEq I]

theorem cfActualArcStockAfter_append31 (s : Axis b I → ℕ)
    (l r : List (CFActualColouredArc31 b m I)) :
    cfActualArcStockAfter31 s (l++r) = cfActualArcStockAfter31 (cfActualArcStockAfter31 s l) r := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => exact ih (remaining s (a.1.1,a.2))

theorem cfActualArcStockAfter_sourceUntouched31 (s : Axis b I → ℕ)
    (l : List (CFActualColouredArc31 b m I)) (i : Fin (b+1)) (r : Option I)
    (h : ∀ a∈l, a.1.1≠i) :
    cfActualArcStockAfter31 s l (i,r) = s (i,r) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    change cfActualArcStockAfter31 (remaining s (a.1.1,a.2)) l (i,r) = s (i,r)
    rw [ih _ (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    have he : (i,r) ≠ (a.1.1,a.2) := fun eq => h a List.mem_cons_self (congrArg Prod.fst eq).symm
    rw [remaining,if_neg he]

#print axioms cfActualArcBodyAfter_append31
#print axioms cfActualArcBodyAfter_untouched31
#print axioms cfActualArcStockAfter_append31
#print axioms cfActualArcStockAfter_sourceUntouched31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
