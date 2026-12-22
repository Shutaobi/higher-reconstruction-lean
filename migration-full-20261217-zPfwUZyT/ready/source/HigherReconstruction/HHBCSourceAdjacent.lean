import HigherReconstruction.HHBCSourceTail
import HigherReconstruction.OddRoofSpinSign
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
open Collector TargetAction
open DiscChart Grid.Sym Grid.Sym.Power.Slice
open scoped TensorProduct Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {W n : ℕ}
set_option maxHeartbeats 900000
local notation "B" => Mixed.Grade k I W 1
local notation "T" => S k I W 1
local notation "J" => SourceFixed k I W

theorem spin_position_sum (o : Weight.Labels I) (z : J (2+n)) :
    (Q₂fixed o n z).val =
      (2:k)⁻¹ • ∑ j : Fin (1+n), act B (spin 1 j)⁻¹ (contracted o n z.val) := by
  rw [fixed_normalized]
  let x := contracted o n z.val
  change (2*(Nat.factorial n:k))⁻¹ • Action.orbit (TargetAction.signed (k:=k) B (1+n)) x = _
  have orbit_slots : Action.orbit (TargetAction.signed (k:=k) B (1+n)) x =
      ∑ j : Fin (1+n), (Nat.factorial n:k) • act B (spin 1 j)⁻¹ x := by
    change (∑ σ : Equiv.Perm (Fin (1+n)), act B σ) x = _
    rw [LinearMap.sum_apply,positions_sum]
    apply Finset.sum_congr rfl
    intro j _
    have e (σ : Equiv.Perm (Fin n)) :
        act B (join 1 σ * (spin 1 j)⁻¹) x = act B (spin 1 j)⁻¹ x := by
      rw [TargetAction.act_mul,LinearMap.comp_apply]
      exact congrArg (act B (spin 1 j)⁻¹) (tail_fixed o σ z)
    simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_perm,
      Fintype.card_fin,Nat.cast_smul_eq_nsmul]
  rw [orbit_slots,← Finset.smul_sum,smul_smul,mul_inv_rev]
  have nz : (Nat.factorial n:k) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [mul_comm ((Nat.factorial n:k)⁻¹),mul_assoc,inv_mul_cancel₀ nz,mul_one]

def adjacentSlot (o : Weight.Labels I) (j : Fin (1+n)) : T (2+n) →ₗ[k] T (1+n) :=
    (act B (spin 1 j)⁻¹).comp ((contracted o n).comp (act B (spin 2 j)))

theorem fixed_adjacent (o : Weight.Labels I) (z : J (2+n)) :
    (Q₂fixed o n z).val = (2:k)⁻¹ • ∑ j : Fin (1+n), adjacentSlot o j z.val := by
  rw [spin_position_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [adjacentSlot,LinearMap.comp_apply,LinearMap.comp_apply]
  have e : act B (spin 2 j) z.val = z.val :=
    (Action.stable_iff _ _).mp z.property (spin 2 j)
  rw [e]

omit [CharZero k] [Fintype I] [DecidableEq I] in
theorem slot_sign (d : Fin (2+n) → ℤ) (j : Fin (1+n)) :
    let p := blockAt 2 j d 0 + blockAt 2 j d 1
    let t := Grid.Sym.Power.Slice.prepend (p+1) (eraseAt 2 j d)
    Weight.χ k (inversions d (spin 2 j)) *
      Weight.χ k (inversions t (spin 1 j)⁻¹) =
    Weight.χ k (∑ i : Fin n, if i.val < j.val then eraseAt 2 j d i else 0) := by
  dsimp only
  let p := blockAt 2 j d 0 + blockAt 2 j d 1
  let d' := replaceAt 2 j d (p+1)
  let r := ∑ i : Fin n, if i.val < j.val then eraseAt 2 j d i else 0
  have h := sign_cocycle k d' (spin 1 j) (spin 1 j)⁻¹
  rw [mul_inv_cancel,inversions_id,show Weight.χ k 0 = 1 by simp [Weight.χ]] at h
  have eh : d' ∘ spin 1 j = Grid.Sym.Power.Slice.prepend (p+1) (eraseAt 2 j d) :=
    replaceAt_word 2 j d (p+1)
  rw [eh] at h
  have h₁ : inversions d' (spin 1 j) = (p+1)*r := by
    rw [spin_inv,blockAt,eraseAt,eh,prefix_left,prefix_right,Fintype.sum_unique]
  rw [h₁] at h
  have h₂ : Weight.χ k
      (inversions (Grid.Sym.Power.Slice.prepend (p+1) (eraseAt 2 j d)) (spin 1 j)⁻¹) =
      Weight.χ k ((p+1)*r) := by
    rw [← one_mul (Weight.χ k
      (inversions (Grid.Sym.Power.Slice.prepend (p+1) (eraseAt 2 j d)) (spin 1 j)⁻¹)),
      ← show Weight.χ k ((p+1)*r) * Weight.χ k ((p+1)*r) = 1 from
        Weight.sign_square (k:=k) ((p+1)*r),
      mul_assoc,← h,mul_one]
  rw [h₂,spin_inv,Fin.sum_univ_two,← Weight.sign_sum]
  change Weight.χ k (p*r + (p+1)*r) = Weight.χ k r
  apply Weight.sign_congr
  have er : p*r + (p+1)*r = r + 2*(p*r) := by ring
  rw [er]
  omega

#print axioms spin_position_sum
#print axioms fixed_adjacent
#print axioms slot_sign
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
end
