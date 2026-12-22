import HigherReconstruction.HHAngularGraphSymmetric
import HigherReconstruction.DiagonalAngularStarProgram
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
variable {n W : ℕ} {R : Grid.Table P}
open LinearRoof
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.DiagonalMixed

/-!
Reference boundary (Cattaneo–Felder A.4/A.5):
one common angular program, graph count and orientation, with
polynomial Stokes on nonnegative exponents. No assertion is made
that arbitrary lists or measures meet the latter identity.
-/
variable [LinearOrder K]

structure Charts (K : Type z) [Field K] [LinearOrder K] (P : Palette k I) where
  measure : Star.Analytic K k
  labels : Weight.Labels I
  ground : ∀ m, List (Ground k m)
  rows : Schedule P

namespace Charts
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
variable (C : Charts K P)
abbrev program : Program K P := C.measure.program C.labels C.ground C.rows
abbrev geometry : Geometry K k := C.program.geometry
abbrev map : Grid.Table P := Grid.Sym.average (C.program.table C.labels)

/-- An identity requested only on the ordinary polynomial subalgebra.
The integer W selects a finite support enumeration of the bracket,
not a positivity condition on the tested inputs. -/
def Stokes (hw : 1 < W) : Prop := PolyTest hw C.map C.labels

theorem volume : NormalizedVolume C.program := C.measure.normalized

theorem regular : Regular P C.map :=
  Regular.average (P:=P) (R:=C.program.table C.labels) (table_regular _ _ C.volume)

theorem certified (W : ℕ) : Grid.Certified W C.map :=
  Grid.Sym.certified (C.program.certified C.labels W)

theorem first (W : ℕ) : Grid.First W C.map C.labels :=
  Grid.Sym.first (C.measure.table_grid_first C.labels C.ground C.rows W)

theorem flip (W : ℕ) : Grid.Flip W C.map := Grid.Sym.flip _ W

theorem test {hw : 1 < W} (h : C.Stokes hw) : Grid.Test hw C.map C.labels :=
  Regular.test (P:=P) (R:=C.map) C.regular h

def flow (hw : 1 < W) : Series P W := Grid.series hw (C.certified W)

variable (hw : 1 < W)

theorem dg (h : C.Stokes hw) : (C.flow hw).DG C.labels :=
  Grid.dg_of_test hw (C.certified W) (C.flip W) (C.test h)

theorem quasi : Cut.TailQuasi P W (C.flow hw).first :=
  Grid.tail_quasi hw (C.certified W) (C.first W)

variable {f : MvPowerSeries I k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)

include hf in
theorem vertex (hW : 3 < W) :
    (C.flow hw).star (Weight.source f) = evenPoint P ((C.geometry.family P).actual f) :=
  Grid.Sym.exact_star hw (C.program.certified C.labels W) (C.program.first C.labels W)
    hf (C.program.pure C.labels W) hW

include hf in
theorem mc (h : C.Stokes hw) (hW : 3 < W) (ext : DR214Vertex P C.labels W) :
    MC P .even (W:ℤ) (evenPoint P ((C.geometry.family P).actual f)) := by
  rw [← C.vertex hw hf hW]
  exact (C.flow hw).takes_vertex ext (C.dg hw h) (Weight.source_point C.labels hW hf)

end Charts
#print axioms Charts.volume
#print axioms Charts.regular
#print axioms Charts.first
#print axioms Charts.test
#print axioms Charts.dg
#print axioms Charts.quasi
#print axioms Charts.vertex
#print axioms Charts.mc
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
