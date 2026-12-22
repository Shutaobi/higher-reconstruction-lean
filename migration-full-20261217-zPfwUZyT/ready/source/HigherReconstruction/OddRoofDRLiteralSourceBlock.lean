import HigherReconstruction.OddRoofDRLiteralTaylorChain
import HigherReconstruction.OddRoofDRIndexedSourceSquare
import HigherReconstruction.OddRoofDRTargetTotalSquare

/-! Reflect the already proved literal target square through the actual
intertwiner and its positive diagonals, including the empty output. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift
open DiscChart
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {W : ℕ} (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

open Homogeneous.Collector Homogeneous.Collector.TargetInvariant.SumLength
set_option Elab.async false


local notation "E₀" => sourceFamily k I W
local notation "G₀" => InvariantCut.fixed (k:=k) (TargetAction.Degree P W)
local notation "B₀" => Homogeneous.SourcePair.asFixed (k:=k) (W:=W) o
local notation "C₀" => TaylorCanonicalCut.cut (k:=k) (I:=I) (W:=W)

theorem canonical_source_block_square (T : Series P W)
    (h : ∀ n, Function.Injective (TaylorCanonicalCut.F T (n+1) (n+1)))
    (e : (totalDifferential P W).comp (canonicalTaylor T) =
      (canonicalTaylor T).comp (sourceDifferential o)) (n : ℕ) :
    (B₀ n).comp (B₀ (n+1)) = 0 :=
  IndexedTensor.binary_blocks_square (k:=k) E₀ (fun m => ↥(G₀ m)) B₀
    (TaylorCanonicalCut.F T) (TaylorActualCore.no_long T) h (totalDifferential P W)
    (totalDifferential_square_zero P W) e
    (Homogeneous.SourcePair.fixed_at_one_zero (k:=k) (W:=W) o) n

#print axioms canonical_source_block_square
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift
end
