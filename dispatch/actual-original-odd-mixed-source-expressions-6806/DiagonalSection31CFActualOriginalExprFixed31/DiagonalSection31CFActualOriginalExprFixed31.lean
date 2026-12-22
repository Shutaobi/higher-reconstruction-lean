import HigherReconstruction.DiagonalSection31CFActualOriginalExpressions31
import HigherReconstruction.DiagonalSection31CFActualTaylorHalfFixed31
import HigherReconstruction.OddRoofWeight

/-! Original half rows have native fixed parity, and that exact
property is preserved by original native insertion and finite
linear expressions. Thus only the same relative even Laurent residue
classes have to be read in a comparison. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism (E Arrays)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.DiscChart.Weight (Key Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I J : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators





open scoped BigOperators




open HigherReconstruction.OddRoof.Taylor

theorem printedCFOriginalGenFixed31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (g : PrintedCFOriginalGen31 I) :
    Fixed (printedCFOriginalGenEval31 A o P true g) := by
  cases g with
  | row js => exact printedCFActualTaylorHalfFixed31 A o P js
  | insert js ks =>
    change Fixed (HigherReconstruction.OddRoof.Taylor.brace (wt true P.g)
      (printedCFActualTaylorHalf31 A o P js) [(Grid.index ks,printedCFActualTaylorHalf31 A o P ks)])
    refine (printedCFActualTaylorHalfFixed31 A o P js).braces ?_
    intro z hz
    have h : z = (Grid.index ks,printedCFActualTaylorHalf31 A o P ks) := List.mem_singleton.mp hz
    subst z
    exact printedCFActualTaylorHalfFixed31 A o P ks

theorem printedCFOriginalExprFixed31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (f : PrintedCFOriginalExpr31 k I) :
    Fixed (printedCFOriginalExprEval31 A o P true f) := by
  induction f using Finsupp.induction_linear with
  | zero =>
    rw [map_zero,fixed_iff]
    intro w
    simp
  | add x y hx hy =>
    rw [map_add]
    rw [fixed_iff] at hx hy ⊢
    intro w
    rw [Pi.add_apply,map_add,hx w,hy w,smul_add]
  | single g c =>
    rw [printedCFOriginalExprEval31,Finsupp.linearCombination_single]
    exact rel.smul (printedCFOriginalGenFixed31 A o P g) c

theorem printedCFOddFixedCoeffWrongParity31 {S : Type*} {f : Co k (S × ℤ)}
    (h : Fixed f) (w : List (S × ℤ)) (y : S × ℤ)
    (hy : y.2%2 ≠ charge true w%2) : f w y = 0 := by
  by_contra hn
  have h := congrArg (fun a : Letters k (S × ℤ) => a y) ((fixed_iff f).mp h w)
  change push id chargeQ (f w) y = (koszulSign k (degree chargeQ w) • f w) y at h
  rw [push_sign,Finsupp.smul_apply,smul_eq_mul] at h
  have he := mul_right_cancel₀ hn h
  have hc : degree chargeQ w = charge true w := by
    simp only [charge,step,one_mul,degree,chargeQ]
  rw [hc] at he
  unfold koszulSign at he
  split at he <;> split at he
  · exact hy (by omega)
  · norm_num at he
  · norm_num at he
  · exact hy (by omega)

#print axioms printedCFOriginalGenFixed31
#print axioms printedCFOriginalExprFixed31
#print axioms printedCFOddFixedCoeffWrongParity31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
