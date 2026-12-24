import HigherReconstruction.PaperJoins.Sec031GenuineOddQTwoVanishesEntirelyOnEveryEvenWord
import HigherReconstruction.PaperJoins.Sec031ActualOrdinaryBraceNormalizedOnAllOriginalCuts
import HigherReconstruction.HHAngularCFGersten

/-! The actual two positive singleton ordinary Q₂ terms evaluated on
the full even ground subalgebra. Both operands are the literal original
CF rows. This is not a statement that their individual bracket is zero
and is not the entire arity-two L∞ equation. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.HHBarMap
open PolyComparison PolyComparison.Flow
open scoped Classical BigOperators
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]
set_option maxHeartbeats 1000000

private theorem originalEvenSingletonGradeForQ11 (A : Star.Analytic K k)
    (o : Weight.Labels I) (P : Palette k I) (j : Weight.Key I) :
    HigherReconstruction.Characteristic.ArrayGraded (Unsuspend.susp P)
      (Weight.deg j.s j.r) (Unsuspend.component A o P [j]) := by
  have e := congrFun (Unsuspend.undo_taylor A o P) [j]
  change Unsuspend.move (Unsuspend.susp P) (TaylorAt A o P [j]) =
    Unsuspend.component A o P [j] at e
  rw [← e]
  exact Unsuspend.shunt_graded (Unsuspend.susp P) _ _
    (by simpa [Grid.index] using Unsuspend.taylor_typed A o P [j])

private theorem originalDoublePushQ11 {F S : Type} [Field F] (x : S×ℤ →₀ F) :
    push twice zeroQ x = double x := by
  classical
  have sign0 : koszulSign F (0:ℤ)=1 := rfl
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single a c => simp only [push_single,zeroQ,sign0,mul_one,double_single,twice]

/-- The full original (1,1) ordinary Q₂ itself (not only its moved
version or projected output) is literally embedded on doubled even
words. This follows from the genuine signed bracket and true grading
of both physical singleton rows, not from the L∞ relation. -/
theorem originalActualTwoSingletonQTwoOnWholeEvenWord31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (j h : Weight.Key I) (w : List (E P)) :
    Unsuspend.Q₂ (wt true P.g) (Weight.deg j.s j.r) (Weight.deg h.s h.r)
      (physicalOddCF31 A o P [j]) (physicalOddCF31 A o P [h]) (w.map twice) =
    double (Unsuspend.Q₂ (Unsuspend.susp P) (Weight.deg j.s j.r) (Weight.deg h.s h.r)
      (Unsuspend.component A o P [j]) (Unsuspend.component A o P [h]) w) := by
  let p := Weight.deg j.s j.r
  let q := Weight.deg h.s h.r
  let f := Unsuspend.component A o P [j]
  let g := Unsuspend.component A o P [h]
  let F := physicalOddCF31 A o P [j]
  let G := physicalOddCF31 A o P [h]
  have ef : HigherReconstruction.Characteristic.ArrayGraded (Unsuspend.susp P) p f :=
    originalEvenSingletonGradeForQ11 A o P j
  have eg : HigherReconstruction.Characteristic.ArrayGraded (Unsuspend.susp P) q g :=
    originalEvenSingletonGradeForQ11 A o P h
  have eF : HigherReconstruction.Characteristic.ArrayGraded (wt true P.g) p F := by
    simpa [p,F,Grid.index] using original_physical_odd_all_graded31 A o P [j]
  have eG : HigherReconstruction.Characteristic.ArrayGraded (wt true P.g) q G := by
    simpa [q,G,Grid.index] using original_physical_odd_all_graded31 A o P [h]
  have rf := native_signed_CF_actual_even_embedding31 A o P [j]
  have rg := native_signed_CF_actual_even_embedding31 A o P [h]
  have rq : rel twice zeroQ 0
      (Unsuspend.move (Unsuspend.susp P) (Unsuspend.Q₂ (Unsuspend.susp P) p q f g))
      (Unsuspend.move (wt true P.g) (Unsuspend.Q₂ (wt true P.g) p q F G)) := by
    rw [Unsuspend.move_Q₂ ef eg,Unsuspend.move_Q₂ eF eG]
    simpa only [neg_one_smul] using
      (((rf.brackets rg (actual_twice_susp31 P) p q).smul (Weight.χ k (p-1))).smul (-1:k))
  have r := rq w
  rw [deg_zero,zero_add,show koszulSign k (0:ℤ)=1 from rfl,one_smul] at r
  change push twice zeroQ (koszulSign k (Unsuspend.twist (Unsuspend.susp P) w) •
      Unsuspend.Q₂ (Unsuspend.susp P) p q f g w) =
      koszulSign k (Unsuspend.twist (wt true P.g) (w.map twice)) •
      Unsuspend.Q₂ (wt true P.g) p q F G (w.map twice) at r
  rw [map_smul,actual_twice_twist31,originalDoublePushQ11] at r
  let s := koszulSign k (Unsuspend.twist (Unsuspend.susp P) w)
  have cancel := congrArg (fun x : E P→₀ k => s • x) r
  change s • (s • double (Unsuspend.Q₂ (Unsuspend.susp P) p q f g w)) =
     s • (s • Unsuspend.Q₂ (wt true P.g) p q F G (w.map twice)) at cancel
  rw [← mul_smul,← mul_smul,show s*s=1 from Weight.sign_square _,one_smul,one_smul] at cancel
  exact cancel.symm

#print axioms originalActualTwoSingletonQTwoOnWholeEvenWord31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
