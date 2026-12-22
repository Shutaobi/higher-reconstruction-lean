import HigherReconstruction.DiagonalAngularStarSchedule
import HigherReconstruction.HHAngularGraphGrid
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
variable [LinearOrder K] {P : Palette k I}

/-- No replacement of the ground graphs, their orientation, the integration
functional, or the multi-aerial packets. -/
def withProgram (D : Program K P) : Program K P :=
  ⟨D.μ,D.ground,withRows o D.mixed⟩

theorem withProgram_geometry (D : Program K P) : (withProgram o D).geometry = D.geometry := rfl

theorem withProgram_higher (D : Program K P) (js : List (Weight.Key I)) (h : 2 ≤ js.length) :
    (withProgram o D).higher o js = D.higher o js := by
  rw [Program.higher,Program.higher,withProgram_geometry]
  exact congrArg (fun y => if Program.Cubic js then CubicSector.shifted D.geometry P js else y)
    (withRows_higher o D.mixed D.μ js h)

theorem withProgram_table (D : Program K P) :
    (withProgram o D).table o = D.table o := by
  funext js
  match js with
  | [] => rfl
  | [_] => rfl
  | a::b::l => exact withProgram_higher o D (a::b::l) (by simp)

theorem withProgram_mixed (D : Program K P) (hμ : ∀ n, Normalized (D.μ 0 n))
    (js : List (Weight.Key I)) (h : ¬(2 ≤ js.length ∧ Program.Cubic js)) :
    (withProgram o D).table o js = (withProgram o D).mixed.row o D.μ js := by
  match js with
  | [] => rfl
  | [j] => exact (withRows_singleton o D.mixed D.μ hμ j).symm
  | a::b::l =>
    have nh : ¬Program.Cubic (a::b::l) := fun hc => h ⟨by simp,hc⟩
    rw [Program.table,Program.higher,if_neg nh]
    rfl

namespace Analytic
variable (A : Analytic K k) (ground : ∀ m, List (Ground k m)) (S : Schedule P)

def program : Program K P := withProgram o ⟨A.volumes,ground,S⟩

theorem program_table : (A.program o ground S).table o =
    (Program.mk A.volumes ground S).table o :=
  withProgram_table o _

theorem table_mixed (js : List (Weight.Key I))
    (h : ¬(2 ≤ js.length ∧ Program.Cubic js)) :
    (A.program o ground S).table o js = (A.program o ground S).mixed.row o A.volumes js :=
  withProgram_mixed o ⟨A.volumes,ground,S⟩ A.normalized js h

theorem actual_singleton (j : Weight.Key I) :
    (A.program o ground S).table o [j] =
      fun w => P.basic.repr (mixed o (fun _ => j) w.get (A.volumes 0 w.length)
        (rows P o (fun _ => j) w.length)) := by
  funext w
  rw [A.first P o _ _,List.ofFn_get]
  rfl

/-- First-operator equality for all Laurent keys; positive weights are
only needed to restrict the completed array, not to define this table. -/
theorem first_all (j : Weight.Key I) :
    (A.program o ground S).mixed.row o A.volumes [j] = Cut.singleton P o j :=
  A.first_schedule o S j

theorem mixed_grid_first (W : ℕ) :
    Grid.First W ((A.program o ground S).mixed.row o A.volumes) o := by
  intro j hj
  exact (A.first_all o ground S j).trans (Cut.singleton_eq P o W j hj)

theorem table_grid_first (W : ℕ) : Grid.First W ((A.program o ground S).table o) o := by
  intro j hj
  rw [A.table_mixed o ground S [j] (by simp)]
  exact A.mixed_grid_first o ground S W j hj

#print axioms withProgram_geometry
#print axioms withProgram_higher
#print axioms withProgram_table
#print axioms withProgram_mixed
#print axioms program_table
#print axioms table_mixed
#print axioms actual_singleton
#print axioms first_all
#print axioms mixed_grid_first
#print axioms table_grid_first
end Analytic

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

