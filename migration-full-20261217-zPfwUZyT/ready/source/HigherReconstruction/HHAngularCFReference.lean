import HigherReconstruction.HHAngularCFEmitLift
import HigherReconstruction.HHAngularCFInvariant
import HigherReconstruction.DiagonalAngularStarGround
/-! A single coefficient dictionary without user-supplied lists of
graphs or templates. The singleton star, ordered contraction on mixed
vertices, and the ground-only cubic Taylor recipe all read the same
angle-volume data. -/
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

open Star.Occurrence

def first (j : Key I) (w : List (E P)) : Letters k (E P) :=
  P.basic.repr (((Star.Occurrence.multiplicity j:k) * (w.length.factorial:k)⁻¹) •
    ∑ c ∈ colourings j w.length, (Weight.χ k (Cut.reorderEuler o j) *
      koszulSign k (Star.Tau.original (aero j).1 c
        (fun i => Taylor.internal P false (w.get i)))) •
        (aerialInput o k j * Star.hitProduct P c w.get))

theorem first_selected (j : Key I) (w : List (E P)) :
    (Cubic.selected A o P).program.table o [j] w = first o P j w := by
  have h := ground_multinomial (Cubic.selected A o P) j w.get
  rw [List.ofFn_get] at h
  unfold Charts.map at h
  rw [Grid.Sym.single] at h
  exact h

def raw : Grid.Table P
  | [] => 0
  | [j] => first o P j
  | a::b::l => fun w =>
    if Program.Cubic (a::b::l) then Cubic.groundRead P (a::b::l) w A.volumes
    else P.basic.repr (integral P o (b:=(b::l).length) (a::b::l).get w.get
      (A.volumes (b::l).length w.length))

theorem raw_eq :
    (Cubic.selected A o P).program.table o = raw A o P := by
  funext js w
  match js with
  | [] => rfl
  | [j] => exact first_selected A o P j w
  | a::b::l =>
    simp only [raw]
    by_cases e : Program.Cubic (a::b::l)
    · rw [if_pos e,Cubic.pure_selected P A o _ w e (by simp)]
    rw [if_neg e]
    change (A.program o (Cubic.catalogue k) (schedule P o)).table o (a::b::l) w = _
    rw [A.program_table,Program.table,Program.higher,if_neg e]
    exact congrArg P.basic.repr (expansion P o (b:=(b::l).length) (a::b::l).get w.get _)

#print axioms first_selected
#print axioms raw_eq
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
