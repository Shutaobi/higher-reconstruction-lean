import HigherReconstruction.OddRoofDRLiteralSourceRead
import HigherReconstruction.OddRoofDRIndexedSourceColumns

/-! The chosen coproducts are exactly restriction of the ordered tensor
splits. The test of each tensor-square coordinate is jointly faithful;
no projection to cohomology, coinvariants, or a primitive quotient is used. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
open DiscChart InvariantCut
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
set_option Elab.async false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 150000

variable {k : Type} [Field k] [CharZero k]

section
variable (G : ℤ → Type) [∀ p, AddCommGroup (G p)] [∀ p, Module k (G p)]
local notation "J" => fixed (k:=k) G
abbrev orderedCarrier := IndexedTensor.Carrier (fun n => ↥(J n))
local notation "V" => orderedCarrier (k:=k) G

def orderedRead (a b : ℕ) :
    (V ⊗[k] V) →ₗ[k] (TargetAction.Tensor (k:=k) G a ⊗[k] TargetAction.Tensor (k:=k) G b) :=
  (TensorProduct.map (J a).subtype (J b).subtype).comp
    (IndexedTensor.pairProjection (k:=k) (fun n => ↥(J n)) a b)

theorem orderedRead_ext {x y : V ⊗[k] V}
    (h : ∀ a b, orderedRead G a b x = orderedRead G a b y) : x = y := by
  apply IndexedTensor.pairProjection_ext (k:=k) (fun n => ↥(J n))
  intro a b
  exact inclusion_pair_injective (k:=k) G a b (h a b)
end

variable {I : Type} [DecidableEq I] {W : ℕ}
local notation "E₀" => sourceFamily k I W
local notation "A₀" => Mixed.Grade k I W 1
local notation "D₀" => sourceFixedFamily (k:=k) (I:=I) (W:=W)
local notation "C₀" => TaylorCanonicalCut.cut (k:=k) (I:=I) (W:=W)

theorem orderedRead_source (a b : ℕ) (x : sourceCarrier k I W) :
    orderedRead A₀ a b (sourceDeconcat x) = SourcePair.split 1 a b (x (a+b)).val := by
  have h : sourceDeconcat (k:=k) (I:=I) (W:=W) = IndexedTensor.deconcat (k:=k) E₀ D₀ :=
    IndexedTensor.sourceDirect_eq (k:=k) E₀ D₀ C₀ (source_placed (k:=k) (I:=I) (W:=W))
  rw [h]
  change TensorProduct.map (fixed (k:=k) A₀ a).subtype (fixed (k:=k) A₀ b).subtype
    (((IndexedTensor.pairProjection (k:=k) E₀ a b).comp (IndexedTensor.deconcat (k:=k) E₀ D₀)) x) = _
  rw [IndexedTensor.projection_deconcat]
  exact SourcePair.fixedCut_read (k:=k) (I:=I) (W:=W) (a:=a) (b:=b) (x (a+b))

variable [Fintype I] (P : Palette k I)
local notation "G₀" => TargetAction.Degree P W
theorem orderedRead_target (a b : ℕ) (x : Carrier P W) :
    orderedRead G₀ a b (deconcat P W x) = OrbitSplit.split G₀ a b (x (a+b)).val := by
  have e := LinearMap.congr_fun (projection_deconcat P W a b) x
  change TensorProduct.map (fixed (k:=k) G₀ a).subtype (fixed (k:=k) G₀ b).subtype
    (((pairProjection P W a b).comp (deconcat P W)) x) = _
  rw [e]
  exact InvariantCut.fixedCut_read (k:=k) (a:=a) (b:=b) G₀ (x (a+b))

#print axioms orderedRead_ext
#print axioms orderedRead_source
#print axioms orderedRead_target
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
