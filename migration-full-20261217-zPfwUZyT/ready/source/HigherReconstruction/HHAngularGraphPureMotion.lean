import HigherReconstruction.HHAngularGraphBrace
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

open CubicSector
theorem neutral_shift (js : List (Track J (Key I))) (z : Var J) :
    ((js.map (readK z)).map neutral) = (js.map Prod.fst).map neutral := by
  simp only [List.map_map]
  rfl

theorem extra_shift (js : List (Track J (Key I))) (z : Var J) :
    extra (js.map (readK z)) = extra (js.map Prod.fst) + eval z (tally js) := by
  induction js with
  | nil => simp [tally,extra]
  | cons j l ih =>
    simp only [List.map_cons,extra,List.sum_cons,tally_cons,map_add,readK] at ih ⊢
    rw [ih]
    abel

theorem word_shift (w : List (Track J (E P))) (z : Var J) :
    ((w.map (readG z)).map Prod.snd).sum =
      ((w.map Prod.fst).map Prod.snd).sum + eval z (tally w) := by
  induction w with
  | nil => simp [tally]
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,tally_cons,map_add,readG,axis] at ih ⊢
    rw [ih]
    abel

variable (G : Geometry K k)

theorem pure_move (js : List (Key I)) (w : List (Track J (E P))) (z : Var J) :
    G.pureRow P js (w.map (readG z)) =
      Unfold.shift (eval z (tally w)) (G.pureRow P js (w.map Prod.fst)) := by
  simp only [pureRow,Pi.smul_apply,map_smul]
  rw [lift_even _ _ _ _ (w.map (readG z)),lift_even _ _ _ _ (w.map Prod.fst),
    shift_join,word_shift]
  simp only [List.map_map]
  rfl

theorem shifted_move (js : List (Track J (Key I))) (w : List (Track J (E P))) (z : Var J) :
    shifted G P (js.map (readK z)) (w.map (readG z)) =
      Unfold.shift (eval z (tally js + tally w)) (shifted G P (js.map Prod.fst) (w.map Prod.fst)) := by
  rw [CubicSector.shifted,CubicSector.shifted,neutral_shift,extra_shift,pure_move,shift_join,shift_join,map_add,
    show eval z (tally w)+(extra (js.map Prod.fst) + eval z (tally js)) =
      extra (js.map Prod.fst) + (eval z (tally js) + eval z (tally w)) by abel]

theorem cubic_regular (P : Palette k I) : Regular P (shifted G P) := by
  intro J js w
  simp only [shifted_move]
  exact Wave.fixed _ _ _

theorem cubic_shift (js : List (Track J (Key I))) (z : Var J) :
    Program.Cubic (js.map (readK z)) ↔ Program.Cubic (js.map Prod.fst) := by
  simp only [Program.Cubic,List.forall_mem_map]
  rfl

#print axioms extra_shift
#print axioms word_shift
#print axioms pure_move
#print axioms shifted_move
#print axioms cubic_regular
#print axioms cubic_shift
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
