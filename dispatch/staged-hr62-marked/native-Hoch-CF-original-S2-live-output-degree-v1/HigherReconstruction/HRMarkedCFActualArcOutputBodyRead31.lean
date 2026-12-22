import HigherReconstruction.HRMarkedCFActualArcLiveOutputStock31
import HigherReconstruction.HRMarkedCFActualArcOutputBidegree31
import HigherReconstruction.HRMarkedCFActualArcIncomingSwap31

/-! The actual final body degrees from sequential τ are the first
components of the same original incoming-row bidegrees used by the
verified vertex reorder. No alternative degree convention is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open scoped Classical
variable {I : Type} {b m : ℕ}
set_option maxHeartbeats 1450000

theorem cfActualArcFlagShift_first31 (r : Option I) :
    (flag r).shift.1 = -axisDegree r := by
  cases r <;> simp [flag,Label.shift,axisDegree]

theorem cfActualArcBodyAfter_output31 (d : Vertex b m → Angle.Pair)
    (l : List (CFActualColouredArc31 b m I)) :
    cfActualArcBodyAfter31 (fun v => (d v).1) l = fun v => (cfActualArcOutputBidegree31 l d v).1 := by
  induction l generalizing d with
  | nil =>
    funext v
    simp only [cfActualArcBodyAfter31,cfActualArcOutputBidegree31,cfActualArcIncomingColours31,
      List.filter_nil,List.map_nil,List.sum_nil,add_zero]
  | cons a l ih =>
    let d' : Vertex b m → Angle.Pair := fun v =>
      if a.1.2=v then d v+(flag a.2).shift else d v
    have hd : cfActualArcBody31 a.1 a.2 (fun v => (d v).1) = fun v => (d' v).1 := by
      funext v
      by_cases h : a.1.2=v
      · simp only [cfActualArcBody31,if_pos h,d']
        change (d v).1-axisDegree a.2 = (d v).1+(flag a.2).shift.1
        rw [cfActualArcFlagShift_first31,sub_eq_add_neg]
      · simp only [cfActualArcBody31,if_neg h,d',sub_zero]
    rw [cfActualArcBodyAfter31,hd,ih]
    funext v
    by_cases h : a.1.2=v
    · simp only [cfActualArcOutputBidegree31,cfActualArcIncomingColours_cons31,if_pos h,
        List.map_cons,List.sum_cons,d',add_assoc]
    · simp only [cfActualArcOutputBidegree31,cfActualArcIncomingColours_cons31,if_neg h,d']

variable [DecidableEq I] [Fintype I]

theorem cfActualArcLiveOutput_read31 (s : Axis b I → ℕ) (d : Vertex b m → Angle.Pair)
    (l : List (CFActualColouredArc31 b m I)) (live : consume s (cfActualArcSites31 l) ≠ 0) :
    total (cfActualArcStockAfter31 s l) (cfActualArcBodyAfter31 (fun v => (d v).1) l) =
      fun v => (cfActualArcOutputBidegree31 l d v).1 := by
  rw [cfActualArcLiveTotalOutput31 s (fun v => (d v).1) l live,cfActualArcBodyAfter_output31]

#print axioms cfActualArcFlagShift_first31
#print axioms cfActualArcBodyAfter_output31
#print axioms cfActualArcLiveOutput_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
