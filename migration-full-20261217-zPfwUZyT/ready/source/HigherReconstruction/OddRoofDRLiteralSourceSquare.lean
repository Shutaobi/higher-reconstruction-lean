import HigherReconstruction.OddRoofDRLiteralSelectedDiagonal
import HigherReconstruction.OddRoofDRLiteralSourceBlock

/-! The same angular data give the actual source square. There is no
source Jacobi, unproved Taylor chain, or formal inverse hypothesis. -/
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

theorem selected_source_block_square (hw : 1 < W)
    (s : Seven (augment (Configuration.raw A o P)) o) (n : ℕ) :
    (B₀ n).comp (B₀ (n+1)) = 0 :=
  canonical_source_block_square o P ((Cubic.selected A o P).flow hw)
    (selected_diagonal_injective A o P hw s) (selected_total_chain A o P hw s) n

theorem selected_source_square (hw : 1 < W)
    (s : Seven (augment (Configuration.raw A o P)) o) :
    (sourceDifferential (k:=k) (W:=W) o).comp (sourceDifferential o) = 0 :=
  IndexedTensor.binary_direct_square (k:=k) E₀ B₀ (selected_source_block_square A o P hw s)

#print axioms selected_source_block_square
#print axioms selected_source_square
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift
end
