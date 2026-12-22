import HigherReconstruction.HHBCSelectedTaylorChain
import HigherReconstruction.OddRoofDRLiteralTaylorLift
import HigherReconstruction.OddRoofDRIndexedTaylorChain
import HigherReconstruction.OddRoofDRFixedSumSigns

/-! Actual all-length intertwining from the same seven geometric Stokes
identities. The block equations are proved inputs, not extra hypotheses. -/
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

namespace Homogeneous.Collector.TargetInvariant.SumLength
variable {P}
local notation "E₀" => sourceFamily k I W
local notation "G₀" => InvariantCut.fixed (k:=k) (TargetAction.Degree P W)
local notation "B₀" => SourcePair.asFixed (k:=k) (W:=W) o

def sourceDifferential : sourceCarrier k I W →ₗ[k] sourceCarrier k I W :=
  IndexedTensor.binaryDirect E₀ B₀

theorem canonicalTaylor_chain (T : Series P W)
    (h : ∀ n m, TaylorActualCore.left T n m = TaylorDefect.right T o n m) :
    (totalDifferential P W).comp (canonicalTaylor T) =
      (canonicalTaylor T).comp (sourceDifferential o) :=
  IndexedTensor.taylorTotal_chain E₀ B₀ (fun m => ↥(G₀ m))
    (TaylorCanonicalCut.F T) (TaylorActualCore.no_long T)
    (totalDifferential P W) (unaryFixed P W) (binaryFixed P W)
    (projection_totalDifferential P W) (fun m => h 0 m) (fun n m => h (n+1) m)

#print axioms canonicalTaylor_chain
end Homogeneous.Collector.TargetInvariant.SumLength

theorem selected_total_chain (hw : 1 < W)
    (s : Seven (augment (Configuration.raw A o P)) o) :
    (totalDifferential P W).comp (canonicalTaylor ((Cubic.selected A o P).flow hw)) =
      (canonicalTaylor ((Cubic.selected A o P).flow hw)).comp (sourceDifferential o) :=
  canonicalTaylor_chain o _ (selected_chain A o P hw s)

#print axioms selected_total_chain
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift
end
