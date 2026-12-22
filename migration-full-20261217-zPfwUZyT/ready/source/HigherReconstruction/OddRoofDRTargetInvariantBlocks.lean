import HigherReconstruction.OddRoofDRTargetInvariantPair
import HigherReconstruction.OddRoofDRInvariantExtremes

/-! Fixed factor maps and exact block tests for the concrete target. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.InvariantCut
open Finset DiscChart TargetAction Grid.Sym Grid.Sym.Power.Slice
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct Classical
set_option maxHeartbeats 710000
set_option synthInstance.maxHeartbeats 145000

section Generic
variable {k : Type} [Field k] (G : ℤ → Type)
  [∀ p, AddCommGroup (G p)] [∀ p, Module k (G p)]
local notation "T" => Tensor (k:=k) G
local notation "J" => fixed (k:=k) G

theorem parity_commute {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (act (k:=k) G π).comp (TargetCoUnary.parity (k:=k) G m) =
      (TargetCoUnary.parity (k:=k) G m).comp (act (k:=k) G π) := by
  refine tensor_ext G ?_
  intro d x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,TargetCoUnary.parity_at,map_smul,
    act_at,map_smul,TargetCoUnary.parity_at,smul_smul,smul_smul]
  have e : (∑ i, (d ∘ π) i) = ∑ i, d i := Equiv.sum_comp π d
  rw [e,mul_comm]

theorem parity_fixed {m : ℕ} (z : J m) :
    TargetCoUnary.parity G m z.val ∈ J m := by
  rw [Action.stable_iff]
  intro π
  change act G π (TargetCoUnary.parity G m z.val) = _
  rw [← LinearMap.comp_apply,parity_commute,LinearMap.comp_apply]
  exact congrArg (TargetCoUnary.parity G m)
    ((Action.stable_iff (signed G m) z.val).mp z.property π)

theorem add_block {a b : ℕ} {x y : T a ⊗[k] T b}
    (hx : BlockFixed G x) (hy : BlockFixed G y) : BlockFixed G (x+y) := by
  intro π σ
  rw [map_add,hx π σ,hy π σ]

theorem block_map_of_fixed {a b c e : ℕ}
    (f : T a →ₗ[k] T c) (g : T b →ₗ[k] T e)
    (hf : ∀ x : J a, f x.val ∈ J c) (hg : ∀ y : J b, g y.val ∈ J e)
    (z : J a ⊗[k] J b) :
    BlockFixed G (TensorProduct.map f g (TensorProduct.map (J a).subtype (J b).subtype z)) := by
  let F : J a →ₗ[k] J c := (f.comp (J a).subtype).codRestrict (J c) hf
  let K : J b →ₗ[k] J e := (g.comp (J b).subtype).codRestrict (J e) hg
  have r : TensorProduct.map f g (TensorProduct.map (J a).subtype (J b).subtype z) =
      TensorProduct.map (J c).subtype (J e).subtype (TensorProduct.map F K z) := by
    rw [← LinearMap.comp_apply,← LinearMap.comp_apply,← TensorProduct.map_comp,
      ← TensorProduct.map_comp]
    rfl
  rw [r]
  exact block_of_image G _

theorem fixed_small {m : ℕ} (hm : m ≤ 1) (z : T m) : z ∈ J m := by
  apply fixed_adjacent G z
  intro i j h
  have h' := j.isLt
  omega

variable [CharZero k]
theorem block_map_of_split {a b c e : ℕ}
    (f : T a →ₗ[k] T c) (g : T b →ₗ[k] T e)
    (hf : ∀ x : J a, f x.val ∈ J c) (hg : ∀ y : J b, g y.val ∈ J e)
    (z : J (a+b)) :
    BlockFixed G (TensorProduct.map f g (OrbitSplit.split G a b z.val)) := by
  rw [← fixedCut_read G z]
  exact block_map_of_fixed G f g hf hg (fixedCut G z)
end Generic

section Concrete
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
  (P : Palette k I) (W : ℕ)
local notation "T" => TargetAction.OutTensor (k:=k) P W
local notation "G₀" => TargetAction.Degree P W
local notation "J" => fixed (k:=k) G₀

theorem splitOut_eq (a b : ℕ) :
    OrderedSplit.out P W a b = OrbitSplit.split G₀ a b := rfl

theorem output_cast {m n : ℕ} (e : m=n) :
    TargetCoBinary.castOut P W e = relocate G₀ e := rfl

theorem unary_relocate [CharZero k] {m n : ℕ} (e : m=n) (z : T m) :
    relocate G₀ e (TargetUnary.targetUnary P W m z) =
      TargetUnary.targetUnary P W n (relocate G₀ e z) := by
  subst n
  rw [relocate_refl,relocate_refl]

theorem binary_relocate {m n : ℕ} (e : m=n) (z : T (m+1)) :
    relocate G₀ e (TargetCoBinary.binary P W m z) =
      TargetCoBinary.binary P W n (relocate G₀ (congrArg (·+1) e) z) := by
  subst n
  rw [relocate_refl]
  have e' : (congrArg (·+1) (rfl:m=m)) = (rfl:m+1=m+1) := rfl
  rw [e',relocate_refl]

variable [CharZero k]

theorem unary_block {l r : ℕ} (z : J (l+r))
    (hL : ∀ x : J l, TargetUnary.targetUnary P W l x.val ∈ J l)
    (hR : ∀ x : J r, TargetUnary.targetUnary P W r x.val ∈ J r) :
    BlockFixed G₀ (OrbitSplit.split G₀ l r (TargetUnary.targetUnary P W (l+r) z.val)) := by
  have e := LinearMap.congr_fun (TargetCoUnary.target_unary_deconcat P W l r) z.val
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearEquiv.coe_coe,splitOut_eq] at e
  rw [e]
  exact add_block G₀
    (block_map_of_split G₀ _ _ hL (fun x => x.property) z)
    (block_map_of_split G₀ _ _ (parity_fixed G₀) hR z)

theorem binary_block {l r : ℕ} (z : J ((l+r)+1))
    (hL : ∀ x : J (l+1), TargetCoBinary.binary P W l x.val ∈ J l)
    (hR : ∀ x : J (r+1), TargetCoBinary.binary P W r x.val ∈ J r) :
    BlockFixed G₀ (OrbitSplit.split G₀ l r (TargetCoBinary.binary P W (l+r) z.val)) := by
  let x : J ((l+1)+r) := ⟨relocate G₀ (TargetCoBinary.eL l r).symm z.val,
    relocate_fixed G₀ _ _ z.property⟩
  let y : J (l+(r+1)) := ⟨relocate G₀ (TargetCoBinary.eR l r).symm z.val,
    relocate_fixed G₀ _ _ z.property⟩
  have e := LinearMap.congr_fun (TargetCoBinary.binary_deconcat P W l r) z.val
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearEquiv.coe_coe,splitOut_eq,
    TargetCoBinary.splitLeft,TargetCoBinary.splitRight,output_cast] at e
  change OrbitSplit.split G₀ l r (TargetCoBinary.binary P W (l+r) z.val) =
      TensorProduct.map (TargetCoBinary.binary P W l) LinearMap.id
        (OrbitSplit.split G₀ (l+1) r x.val) +
      TensorProduct.map (TargetCoUnary.parity G₀ l) (TargetCoBinary.binary P W r)
        (OrbitSplit.split G₀ l (r+1) y.val) at e
  rw [e]
  exact add_block G₀
    (block_map_of_split G₀ _ _ hL (fun a => a.property) x)
    (block_map_of_split G₀ _ _ (parity_fixed G₀) hR y)
end Concrete

#print axioms parity_fixed
#print axioms block_map_of_split
#print axioms unary_block
#print axioms binary_block
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.InvariantCut

