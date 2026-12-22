import HigherReconstruction.OddRoofGridExchange
import HigherReconstruction.OddRoofProbeDensity
/-! A table is symmetric and intertwines the shifted coalgebra
differentials on its entire completion as soon as both are checked
on unit-amplitude monomial lists. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}

variable {R : Table P} (hw : 1 < W)

omit [Fintype I] [DecidableEq I] in
theorem out_flip (u v : Word k I) (a b : Letter k I) :
    out (u++a::b::v) = out (u++b::a::v) := by
  simp only [out,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega

theorem Flip.eval (h : Flip W R) (u v : Word k I) (a b : Letter k I) (m : ℕ) :
    eval hw m R (u++a::b::v) =
      Weight.χ k (shift a * shift b) • eval hw m R (u++b::a::v) := by
  rw [Grid.eval,Grid.eval,run_append,run_append]
  apply run_scale
  intro ys hy
  exact h.adjacent hw a b v hy

theorem Flip.swap (h : Flip W R) (g : Certified W R) : (series hw g).Swap := by
  intro u v a b _ _
  funext w
  change extend hw R (u++a::b::v) w =
    Weight.χ k (shift a * shift b) • extend hw R (u++b::a::v) w
  rw [extend,extend,out_flip,h.eval,Pi.smul_apply]

variable [CharZero k]

theorem full_dg (g : Certified W R) (h : Flip W R)
    (a : Probe.OnAtoms (series hw g) o) : (series hw g).DG o :=
  ⟨h.swap hw g,(Probe.whole hw g).equation a hw⟩

#print axioms out_flip
#print axioms Flip.eval
#print axioms Flip.swap
#print axioms full_dg
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
