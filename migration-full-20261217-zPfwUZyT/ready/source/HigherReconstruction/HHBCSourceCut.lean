import HigherReconstruction.HHBCSourceFixed
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
open Collector TargetAction
open DiscChart Grid.Sym Grid.Sym.Power.Slice
open scoped TensorProduct Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {W a b : ℕ}
set_option maxHeartbeats 1300000
local notation "B" => Mixed.Grade k I W 1
local notation "T" => S k I W 1
local notation "J" => SourceFixed k I W

omit [CharZero k] [Fintype I] in
theorem split_pure (d : Fin (a+b) → ℤ) (x : ∀ i, B (d i)) :
    split 1 a b (pure B d x) =
      pure B (left d) (fun i => x (Fin.castAdd b i)) ⊗ₜ[k]
      pure B (right d) (fun j => x (Fin.natAdd a j)) :=
  split_at 1 a b (fun i => letter (k:=k) B (d i) (x i))

omit [CharZero k] [Fintype I] in
theorem split_join (π : Equiv.Perm (Fin a)) (σ : Equiv.Perm (Fin b)) (z : T (a+b)) :
    split 1 a b (act B (join π σ) z) =
      TensorProduct.map (act B π) (act B σ) (split 1 a b z) := by
  have h : (split 1 a b).toLinearMap.comp (act B (join π σ)) =
     (TensorProduct.map (act B π) (act B σ)).comp (split 1 a b).toLinearMap := by
    refine TargetAction.tensor_ext (k:=k) (m:=a+b) B (Z:=T a ⊗[k] T b) ?_
    intro d x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
      act_at,map_smul,split_pure,split_pure,TensorProduct.map_tmul,act_at,act_at,
      join_inv,Weight.sign_sum,TensorProduct.smul_tmul_smul]
    congr 1
    · apply congrArg₂ (fun x y => x ⊗ₜ[k] y)
      · unfold TargetAction.pure
        congr 1
        funext i
        exact congrArg (fun j => letter (k:=k) B (d j) (x j)) (front π σ i)
      · unfold TargetAction.pure
        congr 1
        funext i
        exact congrArg (fun j => letter (k:=k) B (d j) (x j)) (Grid.Sym.Power.Slice.back π σ i)
  exact LinearMap.congr_fun h z

omit [CharZero k] [Fintype I] in
theorem block_orbit (z : T a ⊗[k] T b) :
    TensorProduct.map
      (Action.orbit (TargetAction.signed (k:=k) B a))
      (Action.orbit (TargetAction.signed (k:=k) B b)) z =
    ∑ π : Equiv.Perm (Fin a), ∑ σ : Equiv.Perm (Fin b),
      TensorProduct.map (act (k:=k) B π) (act (k:=k) B σ) z := by
  have h : TensorProduct.map
      (Action.orbit (TargetAction.signed (k:=k) B a))
      (Action.orbit (TargetAction.signed (k:=k) B b)) =
     ∑ π : Equiv.Perm (Fin a), ∑ σ : Equiv.Perm (Fin b),
      TensorProduct.map (act (k:=k) B π) (act (k:=k) B σ) := by
    apply TensorProduct.ext'
    intro x y
    simp only [TensorProduct.map_tmul,Action.orbit_apply,TensorProduct.sum_tmul,
      TensorProduct.tmul_sum,LinearMap.sum_apply,TargetAction.signed]
    rw [Finset.sum_comm]
  simpa only [LinearMap.sum_apply] using LinearMap.congr_fun h z

def fixedCut : J (a+b) →ₗ[k] (J a ⊗[k] J b) :=
    ((Nat.factorial (a+b):k)⁻¹ • ∑ τ : Cuts a b,
      (TensorProduct.map (sourceOrbit a) (sourceOrbit b)).comp
        ((split 1 a b).toLinearMap.comp (act B τ.val))).comp (J (a+b)).subtype

omit [Fintype I] in
theorem fixedCut_read (z : J (a+b)) :
    TensorProduct.map (J a).subtype (J b).subtype (fixedCut z) = split 1 a b z.val := by
  let L := (split 1 a b : T (a+b) ≃ₗ[k] T a ⊗[k] T b).toLinearMap
  let ρ := TargetAction.signed (k:=k) B (a+b)
  have orbit_cut : L (Action.orbit ρ z.val) =
      ∑ τ : Cuts a b, TensorProduct.map
        (Action.orbit (TargetAction.signed (k:=k) B a))
        (Action.orbit (TargetAction.signed (k:=k) B b)) (L (act B τ.val z.val)) := by
    rw [Action.orbit_apply,map_sum,reindex]
    apply Finset.sum_congr rfl
    intro τ _
    rw [block_orbit]
    apply Finset.sum_congr rfl
    intro π _
    apply Finset.sum_congr rfl
    intro σ _
    change L (act B (τ.val * join π σ) z.val) = _
    rw [TargetAction.act_mul,LinearMap.comp_apply]
    exact split_join π σ _
  have factor : (Fintype.card (Equiv.Perm (Fin (a+b))):k) = (Nat.factorial (a+b):k) := by
    rw [Fintype.card_perm,Fintype.card_fin]
  have nz : (Nat.factorial (a+b):k) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (a+b)
  unfold fixedCut
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sum_apply,Submodule.subtype_apply,
    map_smul,map_sum,LinearEquiv.coe_coe]
  have e (r : ℕ) : (J r).subtype.comp (sourceOrbit r) =
      Action.orbit (TargetAction.signed (k:=k) B r) := rfl
  have em (x : T a ⊗[k] T b) :
      TensorProduct.map (J a).subtype (J b).subtype (TensorProduct.map (sourceOrbit a) (sourceOrbit b) x) =
      TensorProduct.map (Action.orbit (TargetAction.signed (k:=k) B a))
        (Action.orbit (TargetAction.signed (k:=k) B b)) x := by
    rw [← LinearMap.comp_apply,← TensorProduct.map_comp,e,e]
  simp only [em]
  change ((Nat.factorial (a+b):k))⁻¹ • (∑ τ : Cuts a b, TensorProduct.map
    (Action.orbit (TargetAction.signed (k:=k) B a))
    (Action.orbit (TargetAction.signed (k:=k) B b)) (L (act B τ.val z.val))) = L z.val
  rw [← orbit_cut,Action.orbit_scale ρ z.property,factor,map_smul,inv_smul_smul₀ nz]

#print axioms split_join
#print axioms fixedCut_read
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
end
