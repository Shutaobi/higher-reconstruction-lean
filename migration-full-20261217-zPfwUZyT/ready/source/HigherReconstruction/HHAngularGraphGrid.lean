import HigherReconstruction.HHAngularGraphProgram
import HigherReconstruction.OddRoofGridVertex
import HigherReconstruction.DiagonalNormalSingletonProfile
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
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Program
variable [LinearOrder K] {P : Palette k I} (A : Program K P) (o : Weight.Labels I)

/-! The monomial graph table, independent of W, on one and the
same geometry. The first coefficient is the actual graded HKR
average, not a new cohomology-class parameter. -/

def table : Grid.Table P
  | [] => 0
  | [j] => Cut.singleton P o j
  | a::b::l => A.higher o (a::b::l)

theorem support (js : List (Weight.Key I)) (w : List (E P))
    (z : E P) (h : z ∈ (A.table o js w).support) :
    (js.map Geometry.order).sum = (w.length:ℤ)+2*(js.length:ℤ)-2 ∧
    Taylor.changeInt P false w z = (js.map intChange).sum ∧
    Taylor.changeExt P w z = (js.map extChange).sum := by
  match js with
  | [] =>
    rw [table,Pi.zero_apply,Finsupp.support_zero] at h
    exact (Finset.notMem_empty z h).elim
  | [j] =>
    have m := Cut.singleton_support P o j h
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      List.length_singleton,Nat.cast_one,Geometry.order,intChange,extChange]
    exact ⟨by rw [m.1];omega,m.2⟩
  | a::b::l => exact A.higher_support o _ w z h

theorem estimate (W : ℕ) (js : List (Weight.Key I)) :
    A.table o js ∈ tail P .even (W:ℤ) (Grid.depth W js) (Grid.index js) := by
  match js with
  | [] => exact Submodule.zero_mem _
  | [j] =>
    simpa only [table,Grid.depth,Grid.index,Grid.deg,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,sub_add_cancel] using Cut.singleton_depth P o W j
  | a::b::l => exact A.higher_tail o W _

theorem certified (W : ℕ) : Grid.Certified W (A.table o) :=
  ⟨rfl,fun js _ => A.estimate o W js⟩

theorem first (W : ℕ) : Grid.First W (A.table o) o :=
  fun j h => Cut.singleton_eq P o W j h

theorem pure (W : ℕ) : Grid.Pure W (A.table o) A.geometry := by
  intro js len h p
  match js with
  | [] => simp at len
  | [_] => simp at len
  | a::b::l => exact A.read_cubic o _ W h p

variable {W : ℕ}

def series (hw : 1 < W) : Series P W := Grid.series hw (A.certified o W)

theorem quasi (hw : 1 < W) : Cut.TailQuasi P W (A.series o hw).first :=
  Grid.tail_quasi hw (A.certified o W) (A.first o W)

theorem star (hw : 1 < W) (hW : 3 < W) {f : MvPowerSeries I k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    (A.series o hw).star (Weight.source f) = evenPoint P ((A.geometry.family P).actual f) :=
  (A.pure o W).star hw (A.certified o W) hW (A.first o W) hf

#print axioms support
#print axioms estimate
#print axioms certified
#print axioms first
#print axioms pure
#print axioms quasi
#print axioms star

end Program
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
