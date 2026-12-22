import HigherReconstruction.OddRoofStrict
import HigherReconstruction.HHBarMonoEvenMul
import HigherReconstruction.HHBarUnfoldLaurent

/-! In the actual suspended even product, the Laurent input periods
move to the original output period. The degree sign, on the same two
exterior labels, is unchanged because the even period has even degree. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism (E)
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

theorem printedCFActualMuEvenPeriod31 (P : Palette k I) (w : List (E P)) :
    mu₀ P w =
      shift (w.map Prod.snd).sum (mu₀ P (w.map (fun z => (z.1,0)))) := by
  match w with
  | [] | [_] | _::_::_::_ => simp [mu₀]
  | [x,y] =>
    have h (z : E P) : P.basic z = period k z.2 • P.basic (z.1,0) := by
      rw [P.basic_eq,P.basic_eq]
      change period k z.2 • z.1.val = period k z.2 • period k 0 • z.1.val
      rw [show period k 0 = 1 from rfl,one_smul]
    have hs : koszulSign k (wt false P.g x) = koszulSign k (wt false P.g (x.1,0)) := by
      change koszulSign k (P.g x.1+2*x.2) = koszulSign k (P.g x.1+2*0)
      rw [mul_zero,add_zero,HigherReconstruction.BarDesuspension.sign_even]
    change koszulSign k (wt false P.g x) • P.basic.repr (P.basic x * P.basic y) =
      shift (x.2+y.2)
        (koszulSign k (wt false P.g (x.1,0)) • P.basic.repr (P.basic (x.1,0)*P.basic (y.1,0)))
    rw [hs,map_smul,h x,h y,P.shift_basic]
    simp only [smul_mul_assoc,mul_smul_comm,← mul_smul,periods]

#print axioms printedCFActualMuEvenPeriod31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
