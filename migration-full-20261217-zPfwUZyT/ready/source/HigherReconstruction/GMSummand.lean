import HigherReconstruction.FEMove
import HigherReconstruction.FANakayama

/-!
# Regular sequences on all finite nonzero retracts
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth.Trace
open IsLocalRing
open scoped Classical
universe u
variable {R M N F G : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F]
    [AddCommGroup G] [Module R G]



theorem retract (i : N →ₗ[R] M) (p : M →ₗ[R] N) (split : p.comp i = LinearMap.id)
    (l : List R) (h : Weak M l) : Weak N l := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [Weak] at h ⊢
    refine ⟨ih h.1,fun n hn => ?_⟩
    have hm := maps l i hn
    rw [map_smul] at hm
    have he : p (i n) = n := LinearMap.congr_fun split n
    exact he ▸ maps l p (h.2 _ hm)

theorem ideal_le [IsLocalRing R] {l : List R} (hl : ∀ x ∈ l, x ∈ maximalIdeal R) :
    ideal l ≤ maximalIdeal R := by
  induction l with
  | nil => rw [ideal];exact bot_le
  | cons x l ih =>
    rw [ideal,sup_le_iff,Ideal.span_singleton_le_iff_mem]
    exact ⟨ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)),hl x (List.mem_cons_self ..)⟩

theorem regular_of_weak [IsLocalRing R] [Module.Finite R M] [Nontrivial M]
    {l : List R} (hl : ∀ x ∈ l, x ∈ maximalIdeal R) (h : Weak M l) : Regular M l := by
  refine ⟨h,?_⟩
  by_contra! bad
  have he : (⊤ : Submodule R M) ≤ ideal l • (⊤ : Submodule R M) := fun x _ => bad x
  obtain ⟨r,hr,hh⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul
    (ideal l) _ Module.Finite.fg_top he
  have hu : IsUnit (1-r) := (isUnit_or_isUnit_one_sub_self r).resolve_left (ideal_le hl hr)
  obtain ⟨x,hx⟩ := exists_ne (0:M)
  apply hx
  apply hu.smul_bijective.1
  dsimp only
  rw [sub_smul,one_smul,hh _ Submodule.mem_top,sub_self,smul_zero]

#print axioms retract
#print axioms regular_of_weak

end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth.Trace

