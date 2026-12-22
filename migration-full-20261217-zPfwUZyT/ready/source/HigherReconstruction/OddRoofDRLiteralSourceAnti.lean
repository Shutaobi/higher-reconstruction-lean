import HigherReconstruction.OddRoofDRLiteralSourceCoderivation
import HigherReconstruction.OddRoofDRLiteralSourceSquare
import HigherReconstruction.OddRoofDRIndexedSourceAnti

/-! Reflect signed oddness back to the actual full source differential
through the same selected Taylor lift as its square-zero law. -/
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


open scoped DirectSum Classical
local notation "A₀" => Homogeneous.Mixed.Grade k I W 1
local notation "S₀" => Homogeneous.SourcePair.parityFixed (k:=k) (I:=I) (W:=W)
local notation "dE" => sourceDifferential (k:=k) (W:=W) o
local notation "SE" => sourceParity (k:=k) (I:=I) (W:=W)

omit [CharZero k] [Fintype I] in
theorem actual_source_parity_square :
    (SE).comp SE = LinearMap.id := by
  have e (m : ℕ) :
      (TargetCoUnary.parity (k:=k) A₀ m).comp (TargetCoUnary.parity (k:=k) A₀ m) =
        LinearMap.id := by
    refine TargetAction.tensor_ext (k:=k) (m:=m) A₀ ?_
    intro d x
    rw [LinearMap.comp_apply,TargetCoUnary.parity_at,map_smul,TargetCoUnary.parity_at,
      smul_smul,Weight.sign_square,one_smul,LinearMap.id_apply]
  have h (m : ℕ) (z : E₀ m) : S₀ m (S₀ m z) = z := by
    rw [source_parity_same]
    apply Subtype.ext
    exact LinearMap.congr_fun (e m) z.val
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  change SE (SE (DirectSum.lof k ℕ E₀ n x)) = DirectSum.lof k ℕ E₀ n x
  rw [sourceParity,DirectSum.lmap_lof,DirectSum.lmap_lof,h]

theorem selected_source_anti (hw : 1 < W)
    (s : Seven (augment (Configuration.raw A o P)) o) :
    (dE).comp SE = (-1:k) • ((SE).comp dE) := by
  let T := (Cubic.selected A o P).flow hw
  exact IndexedTensor.binaryDirect_anti (k:=k) E₀ (fun m => ↥(G₀ m)) B₀ S₀
    (TaylorCanonicalCut.F T) (TaylorActualCore.no_long T)
    (selected_diagonal_injective A o P hw s) (totalDifferential P W) (totalParity P W)
    (totalDifferential_anti P W) (selected_total_chain A o P hw s)
    (canonicalTaylor_parity T) (Homogeneous.SourcePair.fixed_at_one_zero o)

#print axioms actual_source_parity_square
#print axioms selected_source_anti
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift
end
