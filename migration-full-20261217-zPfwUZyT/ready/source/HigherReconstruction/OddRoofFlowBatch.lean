import HigherReconstruction.OddRoofFlowSame
import HigherReconstruction.HHAngularGraphCount
/-! Read the integrated angular recipe in the exact periodic basis
used by the Taylor complex. A row test is sufficient; the sum test
remains equivalent to the full vertex comparison. -/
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


variable {K : Type*} [Field K] (G : Edge.Geometry K k)
  (P : Palette k I) (f : MvPowerSeries I k)

def batchRow (n : ℕ) (w : List (E P)) : Letters k (E P) :=
  Unfold.move false P.g (degree (wt false P.g) w+1)
    (if 3 ≤ w.length then Edge.batch P f ((G.recipe.rows w.length).filter
      (fun D => D.sources.length == n+1)) (word (w.map Prod.fst)) else 0)

theorem angular_batch (n : ℕ) (w : List (E P)) :
    angularRow P ((G.family P).actual f) n w = batchRow G P f n w := by
  rw [angularRow,Unfold.lift,Unfold.even_sign,one_smul,select,G.filtered,List.length_map]
  rfl

variable {G P f}
namespace Series
variable (T : Series P W) {a b : ℕ → LP k I} {x y : LP k I}
    {r s p : ℤ} {u v : Word k I}


def Integrated (G : Edge.Geometry K k) (f : MvPowerSeries I k) : Prop :=
  ∀ (w : List (E P)) (j : E P) (n : ℕ), 1 ≤ n → n < visible W (weight P (W:ℤ) false w j) →
    T.pointRow (Weight.source f) n w j = batchRow G P f n w j

theorem integrated_iff : T.Integrated G f ↔ T.HigherRows G f := by
  simp only [Integrated,HigherRows,angular_batch]

theorem from_batches (ext : DR214 P o W) (g : T.DG o) (h : T.SameFirst o)
    (hW : 3 < W) (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (e : T.Integrated G f) :
    (T.comparison ext g).vertex (Weight.source f) = evenPoint P ((G.family P).actual f) :=
  (T.vertex_iff G ext g h hW hf).mpr (T.higher_of_rows G ((T.integrated_iff).mp e))

#print axioms angular_batch
#print axioms integrated_iff
#print axioms from_batches
end Series
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
