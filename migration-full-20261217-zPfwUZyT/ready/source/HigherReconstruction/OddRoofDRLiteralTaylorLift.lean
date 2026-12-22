import HigherReconstruction.OddRoofDRTaylorActualCore
import HigherReconstruction.OddRoofDRFixedSumBasic
import HigherReconstruction.OddRoofDRIndexedTaylorCoalgebra

/-! Actual finite-length Taylor lift on the normalized invariant tensors.
Each tensor length has all homogeneous degrees, and its internal weight is
restricted to the positive window. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
open DiscChart InvariantCut
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
set_option Elab.async false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 135000

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ} (T : Series P W)
abbrev sourceFamily (k I : Type) [Field k] [DecidableEq I] (W n : ℕ) :=
  ↥(SourcePair.SourceFixed k I W n)
abbrev sourceCarrier (k I : Type) [Field k] [DecidableEq I] (W : ℕ) :=
  IndexedTensor.Carrier (sourceFamily k I W)
local notation "E₀" => sourceFamily k I W
local notation "G₀" => fixed (k:=k) (TargetAction.Degree P W)
local notation "C₀" => TaylorCanonicalCut.cut (k:=k) (I:=I) (W:=W)
local notation "F₁" => TaylorCanonicalCut.F T

def sourceInclude (n : ℕ) : E₀ n →ₗ[k] sourceCarrier k I W :=
  DirectSum.lof k ℕ E₀ n

def sourceDeconcat :
    sourceCarrier k I W →ₗ[k] (sourceCarrier k I W ⊗[k] sourceCarrier k I W) :=
  IndexedTensor.sourceDirect E₀ C₀

def canonicalTaylor : sourceCarrier k I W →ₗ[k] Carrier P W :=
  IndexedTensor.taylorTotal E₀ (fun m => ↥(G₀ m)) F₁

theorem canonicalTaylor_column (n : ℕ) (x : E₀ n) :
    canonicalTaylor T (sourceInclude n x) =
      ∑ m ∈ Finset.range (n+1), includeLength P W m (F₁ n m x) :=
  IndexedTensor.taylorTotal_column E₀ (fun m => ↥(G₀ m)) F₁ n x

theorem canonicalTaylor_read (n m : ℕ) (x : E₀ n) :
    projection P W m (canonicalTaylor T (sourceInclude n x)) = F₁ n m x :=
  IndexedTensor.taylorTotal_read E₀ (fun m => ↥(G₀ m)) F₁ (TaylorActualCore.no_long T) n m x

theorem canonicalTaylor_coalgebra :
    (deconcat P W).comp (canonicalTaylor T) =
      (TensorProduct.map (canonicalTaylor T) (canonicalTaylor T)).comp
        (sourceDeconcat (k:=k) (I:=I) (W:=W)) :=
  IndexedTensor.taylorTotal_coalgebra E₀ C₀ (fun m => ↥(G₀ m)) F₁
    (TaylorActualCore.no_long T) (fixedFamily P W) (TaylorCanonicalCut.deconcat T)

#print axioms canonicalTaylor_column
#print axioms canonicalTaylor_read
#print axioms canonicalTaylor_coalgebra
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
