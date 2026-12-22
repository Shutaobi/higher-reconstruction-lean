import HigherReconstruction.JLReflect

/-!
# Fix the polynomial labels and width, including the empty residual chart
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison
universe z
variable {k I J : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 290000
set_option maxRecDepth 6500

namespace OneWidth

def index (I : Type) [Fintype I] : Labels I :=
  let f := Fintype.equivFin (Option I)
  ⟨fun i => (f i).val,fun _ _ e => f.injective (Fin.ext e)⟩

def width (I : Type) [Fintype I] : ℕ := 3 * (Fintype.card I + 1) + 1

theorem large (I : Type) [Fintype I] :
    3*((Fintype.card I:ℤ)+1) < (width I:ℤ) := by
  unfold width;omega

theorem hw (I : Type) [Fintype I] : 1 < width I := by
  unfold width;omega

theorem hW (I : Type) [Fintype I] : 3 < width I := by
  unfold width;omega

theorem empty : width Empty = 4 := by simp [width]

#print axioms index
#print axioms large
#print axioms hw
#print axioms hW
#print axioms empty
end OneWidth
end HigherReconstruction.ResidueDual.Node.Chart

