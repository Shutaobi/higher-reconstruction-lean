import HigherReconstruction.PaperJoins.Sec033ActualRelativeTaggedWordCutLinearity
import HigherReconstruction.HHAngularCFGersten

/-! Remark3.3: the original suspension change and odd crossing signs are
unchanged under integral central-period translations of any input slot. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.OddRoof.Taylor
variable {k T : Type} [Field k]
set_option maxHeartbeats 650000

theorem relative_move_preserves_balancing33 [CharZero k] (d : Bool) (g : T → ℤ) (s : ℤ)
    (hs : step d*s=2) {f : Co k (T × ℤ)} (hf : PeriodBalanced33 s f) :
    PeriodBalanced33 s (Unsuspend.move (wt d g) f) := by
  intro l r b e n a m
  have h : wt d g (b,e+s*n) = wt d g (b,e)+2*n := by
    simp only [wt]
    rw [mul_add,← mul_assoc,hs]
    ring
  have ht : Unsuspend.twist (wt d g) (l ++ (b,e+s*n)::r) =
      Unsuspend.twist (wt d g) (l ++ (b,e)::r) + 2*(n*r.length) := by
    simp only [Unsuspend.join,Unsuspend.twist,List.length_cons,h]
    ring
  change (koszulSign k (Unsuspend.twist (wt d g) (l ++ (b,e+s*n)::r)) • f _) (a,m+s*n) =
    (koszulSign k (Unsuspend.twist (wt d g) (l ++ (b,e)::r)) • f _) (a,m)
  rw [Finsupp.smul_apply,Finsupp.smul_apply,ht,sign_even,hf l r b e n a m]

theorem relative_odd_cross_sign_tagged33 (g : T → ℤ) (w : List (PeriodTag33 T)) :
    koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true g (w.map (periodApplyTag33 2))) =
      koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true g (w.map Prod.fst)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h : origin g (w.map (periodApplyTag33 2)) = origin g (w.map Prod.fst) := by
      simp only [origin,List.map_map,Function.comp_def,periodApplyTag33]
    simp only [List.map_cons,HigherReconstruction.Characteristic.Unfold.cross,step,one_mul,periodApplyTag33,h]
    rw [koszulSign_add,koszulSign_add,ih]
    have e : (a.1.2+2*a.2)*origin g (w.map Prod.fst) =
        a.1.2*origin g (w.map Prod.fst) + 2*(a.2*origin g (w.map Prod.fst)) := by ring
    rw [e,sign_even]

#print axioms relative_move_preserves_balancing33
#print axioms relative_odd_cross_sign_tagged33
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
