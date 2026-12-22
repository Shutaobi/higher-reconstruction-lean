import HigherReconstruction.HHAngularCFAssemble
import HigherReconstruction.HHAngularCFOperators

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

open OrderingSign

/-- Formula (9) on every nonzero number of aerials, one common top-slot
construction, independent of whether the labels are cubic/pure/mixed. -/
def top (μ : Volumes K k) : Grid.Table P
  | [] => 0
  | a::l => fun w => P.basic.repr (integral P o (b:=l.length) (a::l).get w.get (μ l.length w.length))

def StarPort : Prop :=
  ∀ {m : ℕ} (j : Fin 1 → Key I) (w : Fin m → E P),
    first o P (j 0) (List.ofFn w) =
      P.basic.repr (framed (Star.graph m) P o j w (A.volumes 0 m))

theorem higher (j : Key I) (l : List (Key I)) (hl : 1 ≤ l.length) (w : List (E P)) :
    directed A o P (j::l) w = top o P A.volumes (j::l) w := by
  match l with
  | [] => simp at hl
  | a::l =>
    rw [directed,top]
    split
    · rename_i h
      let x : Fin ((a::l).length+1) → Key I := (j::a::l).get
      have g : Cubic.Large x := by
        rw [Cubic.large_iff,show List.ofFn x = _ from List.ofFn_get _]
        exact h
      simp only [Cubic.Flags.geometric]
      apply congrArg P.basic.repr
      have e := assembled P o w.get A x g hl
      rw [show List.ofFn x = _ from List.ofFn_get _] at e
      exact e
    rfl

theorem uniform (s : StarPort A o P) :
    directed A o P = top o P A.volumes := by
  funext js w
  match js with
  | [] => rfl
  | [j] =>
    have h := s [j].get w.get
    rw [List.ofFn_get] at h
    simp only [directed,top,List.length_nil,integral_one]
    exact h
  | j::u::l => exact higher A o P j _ (by simp) w

theorem uniform_test (s : StarPort A o P) :
    (∀ {n : ℕ} (z : Grid.Sym.Power.Inv k I n),
      Grid.Sym.Power.Slice.Supported (fun j => 0 ≤ j.r) z → ∀ w : List (E P),
        (∀ x ∈ w, 0 ≤ x.2) →
        Grid.Sym.Power.Slice.targetSum (top o P A.volumes) n z w =
        Grid.Sym.Power.Slice.ordinary (top o P A.volumes) o n z w) ↔ A5 A o P := by
  rw [← uniform A o P s]
  exact operator_iff A o P

#print axioms higher
#print axioms uniform
#print axioms uniform_test
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
