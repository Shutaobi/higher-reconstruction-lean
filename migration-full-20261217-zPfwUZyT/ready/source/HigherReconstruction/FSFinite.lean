import HigherReconstruction.FSEquiv
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Every finite module over a complete local noetherian base is complete
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Submodule
universe u
variable {R P : Type u} [CommRing R] [CommRing P]
  {A B E : Type u} [Ring A] [Ring B] [Ring E] [Algebra R A] [Algebra P E]
  {I : Ideal R} {J : Ideal P} {f : B →+* A} {g : B →+* E}


open Filtered

theorem finite_pi (I : Ideal R) (d : ℕ) :
    (I • (⊤ : Submodule R (Fin d → R))) = Submodule.pi Set.univ (fun _ => I) := by
  apply le_antisymm
  · rw [Submodule.smul_le]
    intro r hr x _ i _
    exact I.mul_mem_right (x i) hr
  · intro x hx
    have e : x = ∑ i : Fin d, x i • (Pi.single i (1 : R) : Fin d → R) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    rw [e]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem_smul (hx i (Set.mem_univ _)) trivial)

theorem complete_base (I : Ideal R) [IsPrecomplete I R] :
    Complete (fun n : ℕ => (I^n : Ideal R)) := by
  intro x hx
  have c : ∀ {m n : ℕ}, m ≤ n → x n - x m ∈ I^m := stable (F:=fun n => (I^n : Ideal R)) (fun _ _ h => Ideal.pow_le_pow_right h) hx
  obtain ⟨z,hz⟩ := IsPrecomplete.prec' (I:=I) x (by
    intro m n h
    apply SModEq.symm
    rw [SModEq.sub_mem]
    simpa using c h)
  exact ⟨z,fun n => by simpa [SModEq.sub_mem] using (hz n).symm⟩

variable (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]

theorem precomplete_finite (I : Ideal R) [IsPrecomplete I R] : IsPrecomplete I M where
  prec' x hx := by
    obtain ⟨d,f,hf⟩ := Module.Finite.exists_fin' R M
    have c : Complete (fun n : ℕ => (I^n • (⊤ : Submodule R M))) := by
      apply of_surj (of_pi (ι:=Fin d) (complete_base I)) f hf
      intro n
      rw [←finite_pi,Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr hf]
    obtain ⟨z,hz⟩ := c x (fun n => SModEq.sub_mem.mp (hx (Nat.le_succ n)).symm)
    exact ⟨z,fun n => (SModEq.sub_mem.mpr (hz n)).symm⟩

theorem complete_finite (I : Ideal R) [IsAdicComplete I R] [IsNoetherianRing R]
    [IsLocalRing R] (hne : I ≠ ⊤) : IsAdicComplete I M where
  toIsPrecomplete := precomplete_finite M I
  toIsHausdorff := IsHausdorff.of_isLocalRing I M hne

#print axioms complete_finite
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

