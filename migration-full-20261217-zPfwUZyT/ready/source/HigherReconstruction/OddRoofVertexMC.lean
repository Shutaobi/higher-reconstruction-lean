import HigherReconstruction.OddRoofVertexLimit
import HigherReconstruction.OddRoofSymContact
import HigherReconstruction.OddRoofGridApply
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


theorem Series.takes_direct (T : Series P W) (g : T.DG o)
    {x : LP k I} (h : Weight.Point o W x) : MC P .even (W:ℤ) (T.star x) :=
  T.takes_vertex (Vertex.internal_vertex P o W) g h

namespace Grid
open Edge
variable {K : Type*} [Field K] {G : Geometry K k} {R : Table P}
    (hw : 1 < W) (g : Certified W R) (first : First W R o)
    {f : MvPowerSeries I k} (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)

include first g hf in
theorem Pure.mc_direct (hfli : Flip W R) (a : Test hw R o)
    (h : Pure W R G) (hW : 3 < W) :
    MC P .even (W:ℤ) (evenPoint P ((G.family P).actual f)) :=
  h.mc hw g first hfli a hf hW (Vertex.internal_vertex P o W)

include first g hf in
theorem Sym.mc_direct (a : Test hw (Sym.average R) o)
    (h : Pure W R G) (hW : 3 < W) :
    MC P .even (W:ℤ) (evenPoint P ((G.family P).actual f)) :=
  Sym.mc hw g first a hf h hW (Vertex.internal_vertex P o W)

end Grid
#print axioms Series.takes_direct
#print axioms Grid.Pure.mc_direct
#print axioms Grid.Sym.mc_direct
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
