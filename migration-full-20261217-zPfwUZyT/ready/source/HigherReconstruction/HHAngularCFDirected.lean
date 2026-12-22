import HigherReconstruction.HHAngularCFTensorAll
import HigherReconstruction.HHAngularCFPointed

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
open PolyComparison
namespace Stokes
open Finset
namespace Configuration

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.BarCoderivation
variable [LinearOrder K] (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)

def directed : Grid.Table P
  | [] => 0
  | [j] => first o P j
  | a::b::l => fun w =>
    if Program.Cubic (a::b::l) then Cubic.Flags.geometric P o A.volumes (a::b::l) w
    else P.basic.repr (integral P o (b:=(b::l).length) (a::b::l).get w.get
      (A.volumes (b::l).length w.length))

theorem directed_eq : raw A o P = directed A o P := by
  funext js w
  match js with
  | [] => rfl
  | [j] => rfl
  | a::b::l =>
    simp only [raw,directed]
    split
    · rename_i h
      exact Cubic.Flags.all_edges P o A.volumes _ w h
    rfl

theorem selected_eq : (Cubic.selected A o P).program.table o = directed A o P :=
  (raw_eq A o P).trans (directed_eq A o P)

theorem sym_eq : (Cubic.selected A o P).map = Grid.Sym.average (directed A o P) :=
  congrArg Grid.Sym.average (selected_eq A o P)

#print axioms directed_eq
#print axioms selected_eq
#print axioms sym_eq
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
