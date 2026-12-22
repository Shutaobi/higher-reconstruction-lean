import HigherReconstruction.OddRoofDROrbitSplit

/-! Literal deconcatenation of fixed tensors. This is the homogeneous
generic version of the independently checked source split. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.InvariantCut
open Finset DiscChart TargetAction
open Grid.Sym Grid.Sym.Power.Slice
open scoped TensorProduct Classical
set_option maxHeartbeats 970000
set_option synthInstance.maxHeartbeats 130000

variable {k : Type} [Field k] (G : ℤ → Type)
  [∀ p, AddCommGroup (G p)] [∀ p, Module k (G p)] {a b : ℕ}
local notation "T" => Tensor (k:=k) G

abbrev fixed (m : ℕ) : Submodule k (T m) :=
  Action.stable (TargetAction.signed (k:=k) G m)
local notation "J" => fixed (k:=k) G

theorem split_join (π : Equiv.Perm (Fin a)) (σ : Equiv.Perm (Fin b)) (z : T (a+b)) :
    OrbitSplit.split (k:=k) G a b (act (k:=k) G (join π σ) z) =
      TensorProduct.map (act (k:=k) G π) (act (k:=k) G σ) (OrbitSplit.split (k:=k) G a b z) := by
  have h : (OrbitSplit.split (k:=k) G a b).toLinearMap.comp (act (k:=k) G (join π σ)) =
     (TensorProduct.map (act (k:=k) G π) (act (k:=k) G σ)).comp (OrbitSplit.split (k:=k) G a b).toLinearMap := by
    refine TargetAction.tensor_ext (k:=k) (m:=a+b) G (Z:=T a ⊗[k] T b) ?_
    intro d x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
      act_at,map_smul,OrbitSplit.split_pure,OrbitSplit.split_pure,TensorProduct.map_tmul,act_at,act_at,
      join_inv,Weight.sign_sum,TensorProduct.smul_tmul_smul]
    congr 1
    apply congrArg₂ (fun x y => x ⊗ₜ[k] y)
    · unfold TargetAction.pure
      congr 1
      funext i
      exact congrArg (fun j => letter (k:=k) G (d j) (x j)) (front π σ i)
    · unfold TargetAction.pure
      congr 1
      funext i
      exact congrArg (fun j => letter (k:=k) G (d j) (x j)) (Grid.Sym.Power.Slice.back π σ i)
  exact LinearMap.congr_fun h z

theorem block_orbit (z : T a ⊗[k] T b) :
    TensorProduct.map
      (Action.orbit (TargetAction.signed (k:=k) G a))
      (Action.orbit (TargetAction.signed (k:=k) G b)) z =
    ∑ π : Equiv.Perm (Fin a), ∑ σ : Equiv.Perm (Fin b),
      TensorProduct.map (act (k:=k) G π) (act (k:=k) G σ) z := by
  have h : TensorProduct.map
      (Action.orbit (TargetAction.signed (k:=k) G a))
      (Action.orbit (TargetAction.signed (k:=k) G b)) =
     ∑ π : Equiv.Perm (Fin a), ∑ σ : Equiv.Perm (Fin b),
      TensorProduct.map (act (k:=k) G π) (act (k:=k) G σ) := by
    apply TensorProduct.ext'
    intro x y
    simp only [TensorProduct.map_tmul,Action.orbit_apply,TensorProduct.sum_tmul,
      TensorProduct.tmul_sum,LinearMap.sum_apply,TargetAction.signed]
    rw [Finset.sum_comm]
  simpa only [LinearMap.sum_apply] using LinearMap.congr_fun h z

def orbitInto (m : ℕ) : T m →ₗ[k] J m :=
  (Action.orbit (TargetAction.signed (k:=k) G m)).codRestrict _ (Action.orbit_fixed _)

variable [CharZero k]
def fixedCut : J (a+b) →ₗ[k] (J a ⊗[k] J b) :=
    ((Nat.factorial (a+b):k)⁻¹ • ∑ τ : Cuts a b,
      (TensorProduct.map (orbitInto G a) (orbitInto G b)).comp
        ((OrbitSplit.split (k:=k) G a b).toLinearMap.comp (act (k:=k) G τ.val))).comp (J (a+b)).subtype

theorem fixedCut_read (z : J (a+b)) :
    TensorProduct.map (J a).subtype (J b).subtype (fixedCut G z) = OrbitSplit.split (k:=k) G a b z.val := by
  let L := (OrbitSplit.split (k:=k) G a b : T (a+b) ≃ₗ[k] T a ⊗[k] T b).toLinearMap
  let ρ := TargetAction.signed (k:=k) G (a+b)
  have orbit_cut : L (Action.orbit ρ z.val) =
      ∑ τ : Cuts a b, TensorProduct.map
        (Action.orbit (TargetAction.signed (k:=k) G a))
        (Action.orbit (TargetAction.signed (k:=k) G b)) (L (act (k:=k) G τ.val z.val)) := by
    rw [Action.orbit_apply,map_sum,reindex]
    apply Finset.sum_congr rfl
    intro τ _
    rw [block_orbit]
    apply Finset.sum_congr rfl
    intro π _
    apply Finset.sum_congr rfl
    intro σ _
    change L (act (k:=k) G (τ.val * join π σ) z.val) = _
    rw [TargetAction.act_mul,LinearMap.comp_apply]
    exact split_join G π σ _
  have factor : (Fintype.card (Equiv.Perm (Fin (a+b))):k) = (Nat.factorial (a+b):k) := by
    rw [Fintype.card_perm,Fintype.card_fin]
  have nz : (Nat.factorial (a+b):k) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (a+b)
  unfold fixedCut
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sum_apply,Submodule.subtype_apply,
    map_smul,map_sum,LinearEquiv.coe_coe]
  have e (r : ℕ) : (J r).subtype.comp (orbitInto G r) =
      Action.orbit (TargetAction.signed (k:=k) G r) := rfl
  have em (x : T a ⊗[k] T b) :
      TensorProduct.map (J a).subtype (J b).subtype (TensorProduct.map (orbitInto G a) (orbitInto G b) x) =
      TensorProduct.map (Action.orbit (TargetAction.signed (k:=k) G a))
        (Action.orbit (TargetAction.signed (k:=k) G b)) x := by
    rw [← LinearMap.comp_apply,← TensorProduct.map_comp,e,e]
  simp only [em]
  change ((Nat.factorial (a+b):k))⁻¹ • (∑ τ : Cuts a b, TensorProduct.map
    (Action.orbit (TargetAction.signed (k:=k) G a))
    (Action.orbit (TargetAction.signed (k:=k) G b)) (L (act (k:=k) G τ.val z.val))) = L z.val
  rw [← orbit_cut,Action.orbit_scale ρ z.property,factor,map_smul,inv_smul_smul₀ nz]

#print axioms split_join
#print axioms fixedCut_read
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.InvariantCut

