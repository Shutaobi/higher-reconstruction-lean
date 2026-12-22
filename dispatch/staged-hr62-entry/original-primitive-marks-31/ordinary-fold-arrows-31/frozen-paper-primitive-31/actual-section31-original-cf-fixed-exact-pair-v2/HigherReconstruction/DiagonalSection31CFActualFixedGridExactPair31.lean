import HigherReconstruction.DiagonalSection31CFActualFixedGridRecover31
import HigherReconstruction.DiagonalSection31CFActualFixedGridBlocks31

/-! The ordinary positive input bracket is the same frozen pair, and
its finite lane expansion is unchanged when the output tail is fixed
odd. Use the literal old Grid.extend slot linear map. -/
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
variable [CharZero k] (hW : 1 < W) {R : Table P} (g : FixedGuard31 W R 0 0)
variable {i j : Key I} {ks : List (Key I)}

include g in
theorem fixedExactPair31 (o : Weight.Labels I) (hi : 1 ≤ Weight.wt W i)
    (hj : 1 ≤ Weight.wt W j) (hk : Good W ks) :
    extend hW R (combine o (atom k i) (atom k j) :: letters k ks) =
      reducePair hW R o i j ks := by
  let L : LP k I →ₗ[k] Arrays P :=
    { toFun a := extend hW R ((deg i+deg j,a)::letters k ks)
      map_add' := extend_add hW R [] (letters k ks) (deg i+deg j)
      map_smul' := extend_scale hW R [] (letters k ks) (deg i+deg j) }
  have e (a : LP k I) : extend hW R ((deg i+deg j,a)::letters k ks) = L a := rfl
  change extend hW R ((deg i+deg j,pair o k i j)::letters k ks) = _
  rw [e,exact_expansion hW (pair_slice (W:=W) o k i j),map_sum,reducePair]
  apply sum_congr rfl
  intro t ht
  obtain ⟨hd,ht'⟩ := (lane_iff hW).mp ht
  rw [map_smul,← e,← hd]
  apply congrArg (Weight.entry t (pair o k i j) • ·)
  exact fixedRecover31 hW g (js:=t::ks) (List.forall_mem_cons.mpr ⟨by omega,hk⟩)

#print axioms fixedExactPair31
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
