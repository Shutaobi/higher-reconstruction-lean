import HigherReconstruction.DiagonalSection31CFActualTaylorPositiveEvenTail31
import HigherReconstruction.DiagonalSection31CFActualTaylorEvenAt31
import HigherReconstruction.DiagonalSection31CFActualTaylorZeroAxis31

/-! For a literal unit in an original ground slot, the actual positive
CF finite column vanishes after setting that slot's Laurent variable
to zero. The selected symbol and exterior labels are unchanged. -/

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

open HigherReconstruction.OddRoof.Taylor.Prism (tail_norm)

theorem printedCFActualTaylorUnitAxisCoeff31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (js : List (Key I)) (hjs : js ≠ []) {n : ℕ}
    (a : Fin n → P.S) (i : Fin n) (ha : a i = P.u) (y : E P)
    (u : Fin n → k) (hu : u i = 0) :
    MvPolynomial.eval u (printedCFActualTaylorColumn31 A o P js a y) = 0 := by
  apply printedCFEvalZeroAxis31 _ i _ u hu
  intro e he
  let w : List (E P) := List.ofFn (fun p => (a p,e p))
  have hw : (P.u,(0:ℤ)) ∈ w :=
    List.mem_ofFn.mpr ⟨i,Prod.ext ha he⟩
  have hz : TaylorAt A o P js w = 0 :=
    tail_norm P (printedCFActualTaylorPositiveEvenTail31 A o P 2 js hjs) w hw
  have hread := printedCFActualTaylorColumnEvenAt31 A o P js a e y
  change TaylorAt A o P js w (y.1,y.2+∑ p,e p) = _ at hread
  rw [hz,Finsupp.zero_apply] at hread
  exact hread.symm

#print axioms printedCFActualTaylorUnitAxisCoeff31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
