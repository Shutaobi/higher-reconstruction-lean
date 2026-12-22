import HigherReconstruction.OddRoofDRTargetInvariantDifferential

/-! The checked co-Leibniz laws on the actual canonical fixed carrier,
not only after reading their ambient ordered tensors. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant
open Finset DiscChart InvariantCut TargetAction Grid.Sym
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

section Generic
variable {k : Type} [Field k] [CharZero k] (G : ℤ → Type)
  [∀ p, AddCommGroup (G p)] [∀ p, Module k (G p)]
local notation "T" => Tensor (k:=k) G
local notation "J" => fixed (k:=k) G

def retract (m : ℕ) : T m →ₗ[k] J m :=
  (Nat.factorial m:k)⁻¹ • orbitInto G m

theorem retract_at (m : ℕ) (z : J m) : retract G m z.val = z := by
  apply Subtype.ext
  have c : (Fintype.card (Equiv.Perm (Fin m)):k) = (Nat.factorial m:k) := by
    rw [Fintype.card_perm,Fintype.card_fin]
  have nz : (Nat.factorial m:k) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  change (Nat.factorial m:k)⁻¹ • Action.orbit (signed G m) z.val = z.val
  rw [Action.orbit_scale (signed G m) z.property,c,inv_smul_smul₀ nz]

theorem inclusion_pair_injective (a b : ℕ) :
    Function.Injective (TensorProduct.map (J a).subtype (J b).subtype) := by
  have e (m : ℕ) : (retract G m).comp (J m).subtype = LinearMap.id := by
    apply LinearMap.ext
    intro z
    exact retract_at G m z
  have L : Function.LeftInverse (TensorProduct.map (retract G a) (retract G b))
      (TensorProduct.map (J a).subtype (J b).subtype) := by
    intro z
    rw [← LinearMap.comp_apply,← TensorProduct.map_comp,e,e,TensorProduct.map_id,LinearMap.id_apply]
  exact L.injective

def restrictMap {m n : ℕ} (f : T m →ₗ[k] T n) (h : ∀ z : J m, f z.val ∈ J n) :
    J m →ₗ[k] J n :=
  (f.comp (J m).subtype).codRestrict _ h

omit [CharZero k] in
theorem restrict_pair_read {a b c e : ℕ} (f : T a →ₗ[k] T c) (g : T b →ₗ[k] T e)
    (hf : ∀ z : J a, f z.val ∈ J c) (hg : ∀ z : J b, g z.val ∈ J e) (z : J a ⊗[k] J b) :
    TensorProduct.map (J c).subtype (J e).subtype
        (TensorProduct.map (restrictMap G f hf) (restrictMap G g hg) z) =
      TensorProduct.map f g (TensorProduct.map (J a).subtype (J b).subtype z) := by
  rw [← LinearMap.comp_apply,← LinearMap.comp_apply,← TensorProduct.map_comp,
    ← TensorProduct.map_comp]
  rfl

def parityFixed (m : ℕ) : J m →ₗ[k] J m :=
  restrictMap G (TargetCoUnary.parity G m) (parity_fixed G)

def relocateFixed {m n : ℕ} (e : m=n) : J m →ₗ[k] J n :=
  restrictMap G (relocate G e).toLinearMap (fun z => relocate_fixed G e z.val z.property)

omit [CharZero k] in
theorem relocateFixed_read {m n : ℕ} (e : m=n) (z : J m) :
    (relocateFixed G e z).val = relocate G e z.val := rfl
end Generic

section Concrete
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  (P : Palette k I) (W : ℕ)
local notation "T" => TargetAction.OutTensor (k:=k) P W
local notation "G₀" => TargetAction.Degree P W
local notation "J" => fixed (k:=k) G₀

theorem unaryFixed_deconcat {l r : ℕ} (z : J (l+r)) :
    fixedCut G₀ (unaryFixed P W (l+r) z) =
      TensorProduct.map (unaryFixed P W l) LinearMap.id (fixedCut G₀ z) +
      TensorProduct.map (parityFixed G₀ l) (unaryFixed P W r) (fixedCut G₀ z) := by
  apply inclusion_pair_injective G₀ l r
  rw [map_add,fixedCut_read,unaryFixed_read]
  have h (m : ℕ) : unaryFixed P W m =
      restrictMap G₀ (TargetUnary.targetUnary P W m) (unary_fixed P W m) := rfl
  have e (m : ℕ) : (LinearMap.id : J m →ₗ[k] J m) =
      restrictMap G₀ (LinearMap.id : T m →ₗ[k] T m) (fun z => z.property) := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    rfl
  rw [h,e r,restrict_pair_read,parityFixed,h,restrict_pair_read,fixedCut_read]
  have law := LinearMap.congr_fun (TargetCoUnary.target_unary_deconcat P W l r) z.val
  exact law

def splitLeftFixed (l r : ℕ) : J ((l+r)+1) →ₗ[k] (J (l+1) ⊗[k] J r) :=
  (fixedCut G₀).comp (relocateFixed G₀ (TargetCoBinary.eL l r).symm)

def splitRightFixed (l r : ℕ) : J ((l+r)+1) →ₗ[k] (J l ⊗[k] J (r+1)) :=
  (fixedCut G₀).comp (relocateFixed G₀ (TargetCoBinary.eR l r).symm)

theorem binaryFixed_deconcat {l r : ℕ} (z : J ((l+r)+1)) :
    fixedCut G₀ (binaryFixed P W (l+r) z) =
      TensorProduct.map (binaryFixed P W l) LinearMap.id (splitLeftFixed P W l r z) +
      TensorProduct.map (parityFixed G₀ l) (binaryFixed P W r) (splitRightFixed P W l r z) := by
  apply inclusion_pair_injective G₀ l r
  rw [map_add,fixedCut_read,binaryFixed_read]
  have h (m : ℕ) : binaryFixed P W m =
      restrictMap G₀ (TargetCoBinary.binary P W m) (binary_fixed P W m) := rfl
  have e (m : ℕ) : (LinearMap.id : J m →ₗ[k] J m) =
      restrictMap G₀ (LinearMap.id : T m →ₗ[k] T m) (fun z => z.property) := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    rfl
  rw [h,e r,restrict_pair_read,parityFixed,h,restrict_pair_read,
    splitLeftFixed,splitRightFixed,LinearMap.comp_apply,LinearMap.comp_apply,
    fixedCut_read,fixedCut_read,relocateFixed_read,relocateFixed_read]
  have law := LinearMap.congr_fun (TargetCoBinary.binary_deconcat P W l r) z.val
  exact law
end Concrete

#print axioms inclusion_pair_injective
#print axioms unaryFixed_deconcat
#print axioms binaryFixed_deconcat
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant

