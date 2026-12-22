import HigherReconstruction.FIResidue
import HigherReconstruction.FIFinite

/-!
# Prime avoidance selects a regular cotangent direction
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {S M N F G X Y Z : Type u} [CommRing S] [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N] [AddCommGroup F] [Module S F]
  [AddCommGroup G] [Module S G] [AddCommGroup X] [Module S X]
  [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]


namespace Depth
variable [IsLocalRing S] [IsNoetherianRing S]

theorem strict_square (h : maximalIdeal S ≠ ⊥) :
    ¬maximalIdeal S ≤ maximalIdeal S * maximalIdeal S := by
  intro hl
  rw [←Ideal.smul_eq_mul] at hl
  obtain ⟨r,hr,he⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul
    _ _ (IsNoetherian.noetherian _) hl
  have hu : IsUnit (1-r) := (isUnit_or_isUnit_one_sub_self r).resolve_left hr
  apply h
  apply bot_unique
  intro x hx
  change x = 0
  apply hu.smul_bijective.1
  dsimp only
  rw [sub_smul,one_smul,he x hx,sub_self,smul_zero]

theorem first_parameter (h : maximalIdeal S ≠ ⊥) {n : ℕ}
    (b : Bound S n (S ⧸ maximalIdeal S)) :
    ∃ x ∈ maximalIdeal S, x ∉ maximalIdeal S * maximalIdeal S ∧
      Function.Injective (fun y : S => x*y) := by
  let m := maximalIdeal S
  let T := insert (m*m) (ass (⊥ : Ideal S))
  have hf : T.Finite := (ass_finite _).insert _
  have hp : ∀ P ∈ T, P ≠ m*m → P ≠ m*m → (id P).IsPrime :=
    fun _ ht hn _ => ((Set.mem_insert_iff.mp ht).resolve_left hn).1
  have hn : ¬((m : Set S) ⊆ ⋃ P ∈ T, (P : Set S)) := by
    intro hsub
    obtain ⟨P,hP,hl⟩ := (Ideal.subset_union_prime_finite (I:=m) hf _ _ hp).mp hsub
    change m ≤ P at hl
    rcases Set.mem_insert_iff.mp hP with e|⟨_,a,ha,rfl⟩
    · exact strict_square h (e ▸ hl)
    · exact no_socle h b ⟨a,ha,fun r hr => (mul_comm _ _).trans (ann_mem.mp (hl hr))⟩
  obtain ⟨x,hx,ho⟩ := Set.not_subset.mp hn
  have hd : ∀ P ∈ T, x ∉ P :=
    fun P hP hxP => ho (Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr ⟨hP,hxP⟩⟩)
  refine ⟨x,hx,hd _ (Set.mem_insert _ _),?_⟩
  intro u v he
  dsimp only at he
  by_contra hu
  obtain ⟨P,hP,hl⟩ := extend_ann (J:=(⊥ : Ideal S)) (u-v) (sub_ne_zero.mpr hu)
  apply hd P (Set.mem_insert_of_mem _ hP)
  apply hl
  exact ann_mem.mpr (show (u-v)*x = 0 by rw [mul_comm,mul_sub,he,sub_self])

#print axioms first_parameter
end Depth
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

