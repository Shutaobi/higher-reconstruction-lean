import HigherReconstruction.HHAngularCFApplication
import HigherReconstruction.HHAngularGraphAnalytic

/-! The approved even point row is the original signed even lift of
the exterior graph row selected by its literal number of aerial nodes.
Averaging is removed only in the repeated-slot finite evaluation. -/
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



open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge

def printedCFOriginalGraphCountRow31 (P : Palette k I) (N : Graph.Network P)
    (m : ℕ) (v : List P.S) : Letters k P.S :=
  Graph.correction (select P m (N.terms v.length)) v

def printedCFOriginalGraphLiftRow31 (P : Palette k I) (N : Graph.Network P)
    (d : Bool) (m : ℕ) : Arrays P :=
  lift d P.g P.g 1 (printedCFOriginalGraphCountRow31 P N m)

theorem printedCFOriginalGraphCountParity31 (P : Palette k I) (N : Graph.Network P) (m : ℕ) :
    Parity P.g P.g 1 (printedCFOriginalGraphCountRow31 P N m) := by
  intro w b hb
  exact (Graph.properties hb).2.1

theorem printedCFOriginalEvenPointRow31 (A : Star.Analytic K k) (o : Labels I)
    (P : Palette k I) {W : ℕ} (hW : 1 < W) (hb : 3 < W)
    (f : MvPowerSeries I k) (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) (m : ℕ) :
    ((Cubic.selected A o P).flow hW).pointRow
      (HigherReconstruction.OddRoof.DiscChart.Weight.source f) m =
      printedCFOriginalGraphLiftRow31 P (((Cubic.selected A o P).geometry.family P).actual f) false m := by
  let C := Cubic.selected A o P
  change (Grid.series hW (Grid.Sym.certified (C.program.certified o W))).pointRow
    (HigherReconstruction.OddRoof.DiscChart.Weight.source f) m = _
  rw [Grid.Sym.point_row hW (C.program.certified o W)]
  exact (C.program.pure o W).row hW (C.program.certified o W) hb (C.program.first o W) hf m

#print axioms printedCFOriginalGraphCountParity31
#print axioms printedCFOriginalEvenPointRow31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
