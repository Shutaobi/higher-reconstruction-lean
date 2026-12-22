import HigherReconstruction.DiagonalSection31CFActualOriginalExprEvenImpliesOdd31
import HigherReconstruction.DiagonalSection31CFActualOriginalSourceExpr31
import HigherReconstruction.DiagonalSection31CFActualFixedGridSwap31
import HigherReconstruction.HHAngularGraphAnalytic

/-! Original signed symmetry passes from the actual even Taylor table
to the same odd half table by polynomial equality on the even grid.
The two rows are not interchanged by a comparison of MC classes. -/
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
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]


open scoped BigOperators



open scoped Classical

theorem printedCFOriginalOddGridFlip31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) (W : ℕ) : Grid.Flip W (printedCFOriginalGridTable31 A o P true) := by
  intro js ks i j h
  let l := js++i::j::ks
  let r := js++j::i::ks
  let s := HigherReconstruction.OddRoof.DiscChart.Weight.χ k ((Grid.deg i-1)*(Grid.deg j-1))
  have hl : l ≠ [] := by simp [l]
  have hr : r ≠ [] := by simp [r]
  have he : printedCFActualTaylorParity31 A o P false l =
      s • printedCFActualTaylorParity31 A o P false r := by
    have e := (Cubic.selected A o P).flip W js ks i j h
    change (Cubic.selected A o P).map l = s • (Cubic.selected A o P).map r at e
    rw [← printedCFOriginalGridTable_even31 A o P,
      printedCFOriginalGridTable_pos31 A o P false l hl,
      printedCFOriginalGridTable_pos31 A o P false r hr] at e
    exact e
  let f := printedCFOriginalGenAtom31 k (.row l)
  let g := s • printedCFOriginalGenAtom31 k (.row r)
  have read (d : Bool) :
      printedCFOriginalExprEval31 A o P d f = printedCFActualTaylorParity31 A o P d l ∧
      printedCFOriginalExprEval31 A o P d g = s • printedCFActualTaylorParity31 A o P d r := by
    constructor
    · change printedCFOriginalExprEval31 A o P d (printedCFOriginalGenAtom31 k (.row l)) = _
      rw [printedCFOriginalGenAtom_eval31]
      rfl
    · change printedCFOriginalExprEval31 A o P d (s • printedCFOriginalGenAtom31 k (.row r)) = _
      rw [map_smul,printedCFOriginalGenAtom_eval31]
      rfl
  have hE : printedCFOriginalExprEval31 A o P false f = printedCFOriginalExprEval31 A o P false g := by
    rw [(read false).1,(read false).2]
    exact he
  have hO := printedCFOriginalExprEvenImpliesOdd31 A o P f g hE
  rw [(read true).1,(read true).2] at hO
  change printedCFOriginalGridTable31 A o P true l = s • printedCFOriginalGridTable31 A o P true r
  rw [printedCFOriginalGridTable_pos31 A o P true l hl,printedCFOriginalGridTable_pos31 A o P true r hr]
  exact hO

theorem printedCFOriginalOddGridSwap31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W : ℕ} (hW : 1 < W) (u v : Word k I) (a b : Letter k I) :
    Grid.extend hW (printedCFOriginalGridTable31 A o P true) (u++a::b::v) =
      HigherReconstruction.OddRoof.DiscChart.Weight.χ k (shift a * shift b) •
        Grid.extend hW (printedCFOriginalGridTable31 A o P true) (u++b::a::v) :=
  Grid.fixedExtendSwap31 hW (printedCFOriginalOddGridFlip31 A o P W) u v a b

#print axioms printedCFOriginalOddGridFlip31
#print axioms printedCFOriginalOddGridSwap31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
