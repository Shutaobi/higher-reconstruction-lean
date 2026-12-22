import HigherReconstruction.OddRoofDRLiteralTaylorDiagonal
import HigherReconstruction.OddRoofDRLiteralTaylorFirstInjective

/-! Specialize the faithful diagonal to the same geometric first coefficient. -/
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

theorem selected_diagonal_injective (hw : 1 < W)
    (s : Seven (augment (Configuration.raw A o P)) o) (n : ℕ) :
    Function.Injective (TaylorCanonicalCut.F ((Cubic.selected A o P).flow hw) (n+1) (n+1)) := by
  let T := (Cubic.selected A o P).flow hw
  obtain ⟨f,hf,e⟩ := selected_canonical_first A o P hw s
  exact canonical_diagonal_injective P T (TaylorFirstRead.singleton_injective T f hf e) n

#print axioms selected_diagonal_injective
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift
end
