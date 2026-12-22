import HigherReconstruction.OddRoofDRTargetFixedCut
import HigherReconstruction.OddRoofDRTargetCoBinaryNormTwo
import HigherReconstruction.OddRoofDRTargetPostBinary
import HigherReconstruction.OddRoofDRFixedRange

/-! Canonical target fixed carriers of the finite Taylor lift and the
actual target coderivation coincide. Read its arity-two core with the
single half factor of the checked ordered bracket. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.FixedRange
open Finset DiscChart InvariantCut TargetAction Grid.Sym
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 630000
set_option synthInstance.maxHeartbeats 140000

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ}
local notation "G₀" => TargetAction.Degree P W
local notation "J" => InvariantCut.fixed (k:=k) G₀

theorem fixed_eq (m : ℕ) : fixed P W m = J m := by
  apply Submodule.ext
  intro z
  change (∀ ρ, (outSigned P W m).act ρ z = z) ↔
    z ∈ Action.stable (TargetAction.signed (k:=k) G₀ m)
  exact (Action.stable_iff (TargetAction.signed (k:=k) G₀ m) z).symm

def canonical (m : ℕ) : fixed P W m ≃ₗ[k] J m where
  toFun z := ⟨z.val, fixed_eq (P:=P) (W:=W) m ▸ z.property⟩
  invFun z := ⟨z.val, (fixed_eq (P:=P) (W:=W) m).symm ▸ z.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem canonical_read {m : ℕ} (z : fixed P W m) :
    (canonical (P:=P) (W:=W) m z).val = z.val := rfl

theorem canonical_symm_read {m : ℕ} (z : J m) :
    ((canonical (P:=P) (W:=W) m).symm z).val = z.val := rfl

variable {n : ℕ} (T : Series P W) (r : Fin n → ℤ) (hr : ∀ i, 1 ≤ r i)

def canonicalComponent (m : ℕ) :
    Mixed.sourceTensor k I W r →ₗ[k] J m :=
  (canonical (P:=P) (W:=W) m).toLinearMap.comp
    ((DirectSum.component k ℕ (fun s => ↥(fixed P W s)) m).comp (finiteLift T r hr))

theorem canonical_component_read (m : ℕ) (x : Mixed.sourceTensor k I W r) :
    (canonicalComponent T r hr m x).val = Mixed.assemble T r hr m x := by
  unfold canonicalComponent
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    canonical_read,finite_read,fixed_read]

variable [CharZero k]

theorem canonical_binary_core (z : J 2) :
    core (P:=P) (W:=W) (TargetInvariant.binaryFixed P W 1 z).val =
      (2:k)⁻¹ • core (TargetPair.Q₂ P W 0 z.val) := by
  rw [TargetInvariant.binaryFixed_read,TargetCoBinary.binary_one,LinearMap.smul_apply,map_smul]

theorem canonical_component_binary_read (x : Mixed.sourceTensor k I W r) :
    core (P:=P) (W:=W) (TargetInvariant.binaryFixed P W 1
      (canonicalComponent T r hr 2 x)).val =
      (2:k)⁻¹ • core (TargetPair.Q₂ P W 0 (Mixed.assemble T r hr 2 x)) := by
  rw [canonical_binary_core,canonical_component_read]

theorem canonical_component_half_post (h : Swap T) (d : Fin n → ℤ)
    (x : ∀ i, Piece k I W d r i) :
    core (P:=P) (W:=W) (TargetInvariant.binaryFixed P W 1
      (canonicalComponent T r hr 2 (Mixed.pureInput r d x))).val =
        (2:k)⁻¹ • ∑ s : Finset (Fin n), Shift.sign (fun i => (d i,(x i).val)) s •
          Shift.post T (part (fun i => (d i,(x i).val)) s) (part (fun i => (d i,(x i).val)) sᶜ) := by
  rw [canonical_component_binary_read]
  exact TargetPost.half_post_actual T h d r hr x

#print axioms fixed_eq
#print axioms canonical_component_read
#print axioms canonical_component_binary_read
#print axioms canonical_component_half_post
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.FixedRange

