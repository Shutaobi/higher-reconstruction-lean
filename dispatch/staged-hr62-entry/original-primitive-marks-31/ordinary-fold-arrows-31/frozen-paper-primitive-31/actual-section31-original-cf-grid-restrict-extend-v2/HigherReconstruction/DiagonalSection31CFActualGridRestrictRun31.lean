import HigherReconstruction.OddRoofGridExtend

/-! The literal projection `π f|E₀` commutes with every finite sum of
the original Laurent quadrature, since it acts on the resulting ground
arrays and not on the source Laurent keys. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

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
variable {P : Palette k I} {W : ℕ}
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical

open scoped BigOperators
variable [CharZero k]

theorem restrictStep31 (hW : 1 < W) (m : ℕ) (R : Table P) (l : Letter k I) :
    (fun js => restrict P (step hW m P l R js)) =
      step hW m P l (fun js => restrict P (R js)) := by
  funext js
  change restrict P (∑ j ∈ keys I hW l.1 m, Weight.entry j l.2 • R (js++[j])) =
    ∑ j ∈ keys I hW l.1 m, Weight.entry j l.2 • restrict P (R (js++[j]))
  simp only [map_sum,map_smul]

theorem restrictRun31 (hW : 1 < W) (m : ℕ) (R : Table P) (u : Word k I) :
    (fun js => restrict P (run hW m P u R js)) =
      run hW m P u (fun js => restrict P (R js)) := by
  induction u generalizing R with
  | nil => rfl
  | cons a u ih =>
    change (fun js => restrict P (step hW m P a (run hW m P u R) js)) =
      step hW m P a (run hW m P u (fun js => restrict P (R js)))
    rw [restrictStep31 hW m (run hW m P u R) a,ih R]

theorem restrictEval31 (hW : 1 < W) (m : ℕ) (R : Table P) (u : Word k I) :
    restrict P (eval hW m R u) = eval hW m (fun js => restrict P (R js)) u :=
  congrFun (restrictRun31 hW m R u) []

#print axioms restrictStep31
#print axioms restrictRun31
#print axioms restrictEval31
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
