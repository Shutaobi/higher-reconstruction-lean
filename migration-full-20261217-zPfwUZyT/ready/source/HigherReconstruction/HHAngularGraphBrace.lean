import HigherReconstruction.HHAngularGraphOperator
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

theorem basic_move (x : Track J (E P)) (z : Var J) :
    P.basic (readG z x) = period k (eval z x.2) • P.basic x.1 := by
  rw [P.basic_eq,P.basic_eq]
  change period k (x.1.2+eval z x.2) • x.1.1.val =
    period k (eval z x.2) • period k x.1.2 • x.1.1.val
  rw [← mul_smul,periods,add_comm]

namespace Operator
variable {a b : Move J} {F G : Var J → Arrays P} {p q : Var J → ℤ}

theorem brace (u : Operator P a F) (v : Operator P b G) (s : Stable q) :
    Operator P (a+b) (fun z => Taylor.brace (wt false P.g) (F z) [(q z,G z)]) := by
  intro w
  simp only [Taylor.brace,Taylor.aux,Taylor.cuts_map,List.map_map]
  apply Wave.listed
  rintro ⟨l,m,r⟩ h
  rw [← Taylor.cuts_eq h]
  have e := s.mul ((Stable.fixed 0).add (Stable.word l))
  have es : ∀ z,koszulSign k (q z*(0+degree (wt false P.g) (l.map (readG z)))) =
      koszulSign k (q 0*(0+degree (wt false P.g) (l.map (readG 0)))) := e.sign
  simp only [Function.comp_apply,es]
  exact (u.insertion v l m r).mul _

theorem bracket (u : Operator P a F) (v : Operator P b G) (r : Stable p) (s : Stable q) :
    Operator P (a+b) (fun z => Taylor.bracket (wt false P.g) (p z) (q z) (F z) (G z)) := by
  have t := v.brace u r
  rw [add_comm] at t
  have e : ∀ z,koszulSign k (p z*q z) = koszulSign k (p 0*q 0) := (r.mul s).sign
  simp only [Taylor.bracket,e]
  exact (u.brace v s).sub (t.mul _)

theorem binary (P : Palette k I) :
    Operator P (0:Move J) (fun _ => Taylor.mu₀ P) := by
  intro w
  match w with
  | [] | [_] | _::_::_::_ =>
    simp only [List.map_nil,List.map_cons,Taylor.mu₀]
    exact Wave.zero _ _
  | [x,y] =>
    have e : ∀ z, koszulSign k (wt false P.g (readG z x)) =
        koszulSign k (wt false P.g (readG 0 x)) := (Stable.letter x).sign
    simp only [List.map_nil,List.map_cons,Taylor.mu₀,e]
    have m := Wave.fixed P (x.2+y.2) (P.basic.repr (P.basic x.1 * P.basic y.1))
    simp only [P.shift_basic,map_add] at m
    simp only [basic_move,smul_mul_assoc,mul_smul_comm,← mul_smul,periods,tally,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,zero_add]
    simpa only [show ∀ z,eval z y.2 + eval z x.2 = eval z x.2 + eval z y.2 from fun z => add_comm _ _] using m.mul (koszulSign k (wt false P.g (readG 0 x)))

theorem differential (u : Operator P a F) (r : Stable p) :
    Operator P a (fun z => dAt P .even (p z) (F z)) := by
  have t := (binary P).bracket u (Stable.fixed 1) r
  rw [zero_add] at t
  simp only [dAt,raw,Taylor.δ_eval,Taylor.dg₀_m,Taylor.differential]
  exact t

end Operator
#print axioms basic_move
#print axioms Operator.brace
#print axioms Operator.bracket
#print axioms Operator.binary
#print axioms Operator.differential
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
