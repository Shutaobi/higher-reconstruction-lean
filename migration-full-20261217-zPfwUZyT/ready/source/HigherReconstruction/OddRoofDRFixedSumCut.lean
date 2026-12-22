import HigherReconstruction.OddRoofDRTargetFixedCut
import HigherReconstruction.OddRoofDRIndexedTensorCuts

/-! Specialization of the finite length-sum assembly to the actual
canonical fixed target; all constituent cuts are literally V52 cuts. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
open Finset DiscChart InvariantCut
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxHeartbeats 110000

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] (P : Palette k I) (W : ℕ)
local notation "G₀" => TargetAction.Degree P W
local notation "J" => fixed (k:=k) G₀
private abbrev fixedPiece (n : ℕ) := ↥(J n)

abbrev Carrier := IndexedTensor.Carrier (fixedPiece P W)
abbrev BiPiece (ij : ℕ × ℕ) := IndexedTensor.BiPiece (k:=k) (fixedPiece P W) ij
abbrev BiCarrier := IndexedTensor.BiCarrier (k:=k) (fixedPiece P W)

local notation "V" => Carrier P W
local notation "V₂" => BiCarrier P W
local notation "K₀" => fixedPiece P W
local notation "K₂" => BiPiece P W

def pairEquiv : V ⊗[k] V ≃ₗ[k] V₂ := IndexedTensor.pairEquiv (k:=k) K₀

def projection (l : ℕ) : V →ₗ[k] J l := DirectSum.component k ℕ K₀ l

def pairProjection (l r : ℕ) : V ⊗[k] V →ₗ[k] K₂ (l,r) :=
  TensorProduct.map (projection P W l) (projection P W r)

theorem pair_projection_read (l r : ℕ) :
    (DirectSum.component k (ℕ × ℕ) K₂ (l,r)).comp (pairEquiv P W).toLinearMap =
      pairProjection P W l r :=
  IndexedTensor.pair_projection_read (k:=k) K₀ l r

theorem pairProjection_ext {x y : V ⊗[k] V}
    (h : ∀ l r, pairProjection P W l r x = pairProjection P W l r y) : x=y :=
  IndexedTensor.pairProjection_ext (k:=k) K₀ h

variable [CharZero k]

def fixedFamily (l r : ℕ) : J (l+r) →ₗ[k] K₂ (l,r) := fixedCut G₀

def inputCut (n l r : ℕ) : J n →ₗ[k] K₂ (l,r) :=
  IndexedTensor.inputCut (k:=k) K₀ (fixedFamily P W) n l r

omit [CharZero k] in
theorem inputCut_exact (l r : ℕ) (x : J (l+r)) :
    inputCut P W (l+r) l r x = fixedCut G₀ x :=
  IndexedTensor.inputCut_exact (k:=k) K₀ (fixedFamily P W) l r x

omit [CharZero k] in
theorem inputCut_other {n l r : ℕ} (h : n ≠ l+r) (x : J n) :
    inputCut P W n l r x = 0 :=
  IndexedTensor.inputCut_other (k:=k) K₀ (fixedFamily P W) h x

omit [CharZero k] in
theorem inputCut_cast_read {n l r : ℕ} (h : n=l+r) (x : J n) :
    inputCut P W n l r x = fixedCut G₀ (relocateFixed G₀ h x) := by
  subst n
  rw [inputCut_exact]
  apply congrArg (fixedCut G₀)
  apply Subtype.ext
  exact (relocate_refl G₀ x.val).symm

def cutByLength (n : ℕ) : J n →ₗ[k] V₂ :=
  IndexedTensor.cutByLength (k:=k) K₀ (fixedFamily P W) n

omit [CharZero k] in
theorem cutByLength_read (n l r : ℕ) (x : J n) :
    DirectSum.component k (ℕ × ℕ) K₂ (l,r) (cutByLength P W n x) = inputCut P W n l r x :=
  IndexedTensor.cutByLength_read (k:=k) K₀ (fixedFamily P W) n l r x

def deconcat : V →ₗ[k] V ⊗[k] V := IndexedTensor.deconcat (k:=k) K₀ (fixedFamily P W)

omit [CharZero k] in
theorem deconcat_on_length (n l r : ℕ) (x : J n) :
    pairProjection P W l r (deconcat P W (DirectSum.lof k ℕ K₀ n x)) = inputCut P W n l r x :=
  IndexedTensor.deconcat_on_length (k:=k) K₀ (fixedFamily P W) n l r x

omit [CharZero k] in
theorem projection_deconcat (l r : ℕ) :
    (pairProjection P W l r).comp (deconcat P W) = (fixedCut G₀).comp (projection P W (l+r)) :=
  IndexedTensor.projection_deconcat (k:=k) K₀ (fixedFamily P W) l r

theorem actualCut_injective (l r : ℕ) :
    Function.Injective (fixedCut G₀ : J (l+r) →ₗ[k] K₂ (l,r)) := by
  intro x y e
  apply Subtype.ext
  apply (OrbitSplit.split G₀ l r).injective
  rw [← fixedCut_read G₀ x,← fixedCut_read G₀ y,e]

#print axioms pair_projection_read
#print axioms pairProjection_ext
#print axioms inputCut_cast_read
#print axioms cutByLength_read
#print axioms deconcat_on_length
#print axioms projection_deconcat
#print axioms actualCut_injective
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength

