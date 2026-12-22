import HigherReconstruction.OddRoofFlowHigher
import HigherReconstruction.OddRoofFlowDR
import HigherReconstruction.DiagonalNormalFirstSum
/-! The *same* singleton rule supplies every-tail quasi-isomorphism
and the signed principal graph row. The subsequent component step
only uses the corresponding completed Taylor map. -/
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
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded

namespace Series
variable (T : Series P W) {a b : ℕ → LP k I} {x y : LP k I}
    {r s p : ℤ} {u v : Word k I}


variable {K : Type*} [Field K] (G : Edge.Geometry K k)
  {f : MvPowerSeries I k}

def SameFirst (o : Weight.Labels I) : Prop :=
  ∀ (d : ℤ) (x : Weight.space k I W (d-1) 1),
    T.first (d-1) x.val = Cut.firstPiece P o W 1 d x

theorem same_of_sum
    (h : ∀ (d : ℤ) (x : Weight.space k I W (d-1) 1) {n : ℕ} (w : Fin n → E P),
      T.first (d-1) x.val (List.ofFn w) = Cut.firstSum P o d x.val w) :
    T.SameFirst o := by
  intro d x
  funext v
  induction v using List.ofFnRec with
  | h n w => exact (h d x w).trans (Cut.firstPiece_sum P o W x w).symm

theorem quasi (h : T.SameFirst o) : Cut.TailQuasi P W T.first :=
  Cut.actual_tailQuasi_one P o W T.first h

theorem singleton (h : T.SameFirst o) (hW : 3 < W)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) : T.FirstRead f :=
  (h 2 (Weight.CellLink.scalarIn hW f hf)).trans (Cut.first_scalar P o hW f hf)

theorem components (ext : DR214 P o W) (dr : DR22 P o W)
    (g : T.DG o) (h : T.SameFirst o) :
    Function.Bijective (T.comparison ext g).pi₀ :=
  T.component_equivalence ext dr g (T.quasi h)

theorem vertex_iff (ext : DR214 P o W) (g : T.DG o) (h : T.SameFirst o) (hW : 3 < W)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    (T.comparison ext g).vertex (Weight.source f) = evenPoint P ((G.family P).actual f) ↔
      T.HigherRead G f :=
  T.star_iff_higher G hW hf (T.singleton h hW hf)

#print axioms same_of_sum
#print axioms quasi
#print axioms singleton
#print axioms components
#print axioms vertex_iff
end Series
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
