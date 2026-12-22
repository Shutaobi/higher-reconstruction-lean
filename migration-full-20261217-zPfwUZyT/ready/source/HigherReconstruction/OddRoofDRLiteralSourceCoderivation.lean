import HigherReconstruction.OddRoofDRLiteralTaylorChain
import HigherReconstruction.OddRoofDRLiteralSourceRead
import HigherReconstruction.OddRoofDRIndexedSourceCoderivation

/-! Actual normalized source coderivation and parity compatibility of the
same finite Taylor lift. Neither statement uses the seven geometric inputs. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
open DiscChart
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
set_option Elab.async false
set_option maxHeartbeats 610000
set_option synthInstance.maxHeartbeats 145000

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {W : ℕ} {P : Palette k I} (o : Weight.Labels I)
local notation "E₀" => sourceFamily k I W
local notation "X₀" => sourceCarrier k I W
local notation "S₀" => SourcePair.parityFixed (k:=k) (I:=I) (W:=W)
local notation "D₀" => sourceFixedFamily (k:=k) (I:=I) (W:=W)
local notation "B₀" => SourcePair.asFixed (k:=k) (W:=W) o
local notation "C₀" => TaylorCanonicalCut.cut (k:=k) (I:=I) (W:=W)
local notation "dE" => sourceDifferential (k:=k) (W:=W) o
local notation "id₀" => (LinearMap.id : X₀ →ₗ[k] X₀)
local notation "ΔE" => sourceDeconcat (k:=k) (I:=I) (W:=W)

def sourceParity : X₀ →ₗ[k] X₀ := DirectSum.lmap S₀

theorem source_coLeibniz :
    (ΔE).comp dE =
      ((TensorProduct.map dE id₀ + TensorProduct.map sourceParity dE) :
        (X₀ ⊗[k] X₀) →ₗ[k] (X₀ ⊗[k] X₀)).comp ΔE :=
  IndexedTensor.sourceDirect_coLeibniz (k:=k) E₀ B₀ S₀ D₀ C₀
    (source_placed (k:=k) (I:=I) (W:=W)) (source_local_read (k:=k) (W:=W) o)

theorem canonicalTaylor_parity (T : Series P W) :
    (totalParity P W).comp (canonicalTaylor T) =
      (canonicalTaylor T).comp sourceParity := by
  let G := TargetAction.Degree P W
  refine IndexedTensor.taylorTotal_parity (k:=k) E₀ S₀ (fun m => ↥(InvariantCut.fixed (k:=k) G m))
    (TaylorCanonicalCut.F T) (TaylorActualCore.no_long T) (totalParity P W)
    (parityFixed G) (projection_gradeFamily P W (parityFixed G)) ?_
  intro n m x
  rw [source_parity_same]
  exact TaylorTargetCut.parity_F T n m x

#print axioms source_coLeibniz
#print axioms canonicalTaylor_parity
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
