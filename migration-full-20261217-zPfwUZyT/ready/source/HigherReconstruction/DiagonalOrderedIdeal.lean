import HigherReconstruction.DiagonalQuotientTower

/-!
# Regular sequences as ordered families of coefficient ideals

The regularity check is made on the tail, since new dual generators
are prepended on the left. No coordinate normal form is assumed.
-/
namespace HigherReconstruction.DiagonalRegularCAR
noncomputable section
open DiagonalTower
universe u v w
variable {A : Type u} {J : Type v} [CommRing A] {E : Cochain.{u,w} A}
variable (a : J → A)

def ideal (s : Finset J) : Ideal A := Ideal.span (a '' (↑s : Set J))
def cut (M : Type*) [AddCommGroup M] [Module A M] (s : Finset J) : Submodule A M :=
  ideal a s • (⊤ : Submodule A M)

theorem ideal_empty : ideal a ∅ = ⊥ := by simp [ideal]

theorem cut_empty (M : Type*) [AddCommGroup M] [Module A M] :
    cut a M ∅ = ⊥ := by simp [cut,ideal_empty]

variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

theorem cut_insert [DecidableEq J] (s : Finset J) (i : J) (x : M) :
    x ∈ cut a M (insert i s) ↔ ∃ w : M, x - a i • w ∈ cut a M s := by
  have he : ideal a (insert i s) = Ideal.span {a i} ⊔ ideal a s := by
    rw [ideal,Finset.coe_insert,Set.image_insert_eq,Ideal.span_insert,ideal]
  rw [cut,he,Submodule.sup_smul,Submodule.ideal_span_singleton_smul,Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨w, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
    exact ⟨w, by rw [add_sub_cancel_left]; exact hv⟩
  · rintro ⟨w, hw⟩
    exact ⟨_, (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨w, Submodule.mem_top, rfl⟩, _, hw, add_sub_cancel _ _⟩

theorem cut_map (d : M →ₗ[A] N) (s : Finset J) {x : M} (hx : x ∈ cut a M s) :
    d x ∈ cut a N s := by
  refine Submodule.smul_induction_on (p := fun x => d x ∈ cut a N s) hx ?_ ?_
  · intro c hc y _
    rw [map_smul]
    exact Submodule.smul_mem_smul hc Submodule.mem_top
  · intro u v hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv

variable {B : Type*} [Fintype B] (b : Module.Basis B A M)
include b in
theorem mem_cut (s : Finset J) (x : M) :
    x ∈ cut a M s ↔ ∀ j, b.equivFun x j ∈ ideal a s := by
  constructor
  · intro hx j
    refine Submodule.smul_induction_on
      (p := fun x => b.equivFun x j ∈ ideal a s) hx ?_ ?_
    · intro c hc y _
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hc
    · intro u v hu hv
      rw [map_add, Pi.add_apply]
      exact Submodule.add_mem _ hu hv
  · intro h
    rw [← b.sum_repr x]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem_smul (show (b.repr x) j ∈ ideal a s from h j) Submodule.mem_top

def Nonzero (s : Finset J) (i : J) : Prop := ∀ c, a i * c ∈ ideal a s → c ∈ ideal a s

include b in
theorem cut_regular (s : Finset J) (i : J) (h : Nonzero a s i) (x : M)
    (hx : a i • x ∈ cut a M s) : x ∈ cut a M s := by
  apply (mem_cut a b _ _).mpr
  intro j
  have hf := (mem_cut a b _ _).mp hx j
  rw [map_smul,Pi.smul_apply,smul_eq_mul] at hf
  exact h _ hf

def Regular [DecidableEq J] : List J → Prop
  | [] => True
  | i::s => Nonzero a s.toFinset i ∧ Regular s

#print axioms cut_insert
#print axioms cut_regular
end
end HigherReconstruction.DiagonalRegularCAR
