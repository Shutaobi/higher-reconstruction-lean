import HigherReconstruction.HHBCSourceCut
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
open Collector TargetAction
open DiscChart Grid.Sym Grid.Sym.Power.Slice
open scoped TensorProduct Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {W n : ℕ}
set_option maxHeartbeats 1400000
local notation "B" => Mixed.Grade k I W 1
local notation "T" => S k I W 1
local notation "J" => SourceFixed k I W

def contractBlock (o : Weight.Labels I) : T 2 →ₗ[k] T 1 :=
  (single 1).symm.toLinearMap.comp ((weaken 2 1 (by omega)).comp (two o))

omit [CharZero k] in
theorem cut_contracted (o : Weight.Labels I) (z : T (2+n)) :
    split 1 1 n (contracted o n z) =
      TensorProduct.map (contractBlock o) LinearMap.id (split 1 2 n z) := by
  simp only [contracted,head,prepend,LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rw [← LinearMap.comp_apply,← TensorProduct.map_comp,LinearMap.id_comp,contractBlock,
    LinearMap.comp_assoc]

omit [CharZero k] in
theorem tail_intertwine (o : Weight.Labels I) (σ : Equiv.Perm (Fin n)) (z : T (2+n)) :
    contracted o n (act B (join 1 σ) z) =
      act B (join 1 σ) (contracted o n z) := by
  apply (split 1 1 n).injective
  rw [cut_contracted,split_join,split_join,cut_contracted,TargetAction.act_one,
    TargetAction.act_one,← LinearMap.comp_apply,← LinearMap.comp_apply,
    ← TensorProduct.map_comp,← TensorProduct.map_comp,
    LinearMap.id_comp,LinearMap.id_comp,LinearMap.comp_id,LinearMap.comp_id]

omit [CharZero k] in
theorem tail_fixed (o : Weight.Labels I) (σ : Equiv.Perm (Fin n)) (z : J (2+n)) :
    act B (join 1 σ) (contracted o n z.val) = contracted o n z.val := by
  rw [← tail_intertwine]
  exact congrArg (contracted o n) ((Action.stable_iff _ _).mp z.property (join 1 σ))

theorem position_sum (o : Weight.Labels I) (z : J (2+n)) :
    (Q₂fixed o n z).val =
      (2:k)⁻¹ • ∑ τ : Cuts 1 n, act B (τ.val)⁻¹ (contracted o n z.val) := by
  rw [fixed_normalized]
  let x := contracted o n z.val
  change (2*(Nat.factorial n:k))⁻¹ • Action.orbit (TargetAction.signed (k:=k) B (1+n)) x = _
  have orbit_flip : Action.orbit (TargetAction.signed (k:=k) B (1+n)) x =
      ∑ τ : Cuts 1 n, (Nat.factorial n:k) • act B (τ.val)⁻¹ x := by
    change (∑ σ : Equiv.Perm (Fin (1+n)), act B σ) x = _
    rw [LinearMap.sum_apply,← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin (1+n))))
      (fun σ => act B σ x),reindex]
    apply Finset.sum_congr rfl
    intro τ _
    have e (π : Equiv.Perm (Fin 1)) (σ : Equiv.Perm (Fin n)) :
        act B ((τ.val * join π σ)⁻¹) x = act B (τ.val)⁻¹ x := by
      have h : π = 1 := Equiv.ext fun i => Subsingleton.elim _ _
      subst π
      have h₀ := tail_fixed o σ z
      change act B (join 1 σ) x = x at h₀
      have h₁ := congrArg (act B (join (1 : Equiv.Perm (Fin 1)) σ)⁻¹) h₀
      rw [← LinearMap.comp_apply,← TargetAction.act_mul,mul_inv_cancel,TargetAction.act_one,
        LinearMap.id_apply] at h₁
      rw [mul_inv_rev,TargetAction.act_mul,LinearMap.comp_apply,← h₁]
    simp only [Equiv.inv_apply,e,Finset.sum_const,Finset.card_univ,Fintype.card_perm,
      Fintype.card_fin,Nat.factorial_one,one_nsmul,Nat.cast_smul_eq_nsmul]
  rw [orbit_flip,← Finset.smul_sum,smul_smul,mul_inv_rev]
  have nz : (Nat.factorial n:k) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [mul_comm ((Nat.factorial n:k)⁻¹),mul_assoc,inv_mul_cancel₀ nz,mul_one]

#print axioms position_sum
#print axioms cut_contracted
#print axioms tail_intertwine
#print axioms tail_fixed
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
end
