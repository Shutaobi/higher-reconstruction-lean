import HigherReconstruction.D5GeoSimpleSum

/-!
If there is only one simple module up to isomorphism and Ext¹ of it
against itself vanishes, induction on vector-space dimension splits
every finite module into a finite sum of copies of that simple.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Simples
open HHPrimitive
universe u
variable {F B S : Type u} [Field F] [Ring B] [Algebra F B]
    [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S]

def UniqueSimple (F B S : Type u) [Field F] [Ring B] [Algebra F B]
    [AddCommGroup S] [Module B S] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module F M] [Module B M] [IsScalarTower F B M]
    [Module.Finite F M] [IsSimpleModule B M], Nonempty (S ≃ₗ[B] M)

variable [Module.Finite F B] [Module.Finite F S]
    (unique : UniqueSimple F B S) (dim : Module.finrank F (ExtOne F B S)=0)

include unique dim in
theorem by_size (n : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module F M] [Module B M] [IsScalarTower F B M]
      [Module.Finite F M], Module.finrank F M < n →
        ∃ (ι : Type u) (_ : Fintype ι), Nonempty ((ι → S) ≃ₗ[B] M) := by
  classical
  induction n with
  | zero => intro M _ _ _ _ _ h; omega
  | succ n ih =>
    intro M _ _ _ _ _ h
    rcases subsingleton_or_nontrivial M with hM|hM
    · refine ⟨PEmpty,inferInstance,⟨LinearEquiv.ofBijective 0 ⟨?_,?_⟩⟩⟩
      · intro f g _; exact Subsingleton.elim _ _
      · intro x;exact ⟨0,Subsingleton.elim _ _⟩
    obtain ⟨U,hU⟩ := simple_submodule F B M
    letI := IsSimpleModule.nontrivial B U
    letI : Module.Finite F U := inferInstanceAs (Module.Finite F (U.restrictScalars F))
    letI : Module.Finite F (M ⧸ U) := inferInstanceAs (Module.Finite F (M ⧸ U.restrictScalars F))
    obtain ⟨σ⟩ := unique U
    let i := U.subtype.comp σ.toLinearMap
    have mono : Function.Injective i := Subtype.val_injective.comp σ.injective
    have ex (m : M) : U.mkQ m=0 ↔ ∃ x, i x=m := by
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      constructor
      · intro hm
        obtain ⟨x,hx⟩ := σ.surjective ⟨m,hm⟩
        exact ⟨x,congrArg Subtype.val hx⟩
      · rintro ⟨x,rfl⟩; exact (σ x).property
    have small : Module.finrank F (M ⧸ U)<n := by
      have e : Module.finrank F (M ⧸ U)+Module.finrank F U=Module.finrank F M :=
        (U.restrictScalars F).finrank_quotient_add_finrank
      have t : 0<Module.finrank F U := Module.finrank_pos
      omega
    obtain ⟨ι,hι,⟨q⟩⟩ := ih (M ⧸ U) small
    exact ⟨Option ι,inferInstance,split_sum i U.mkQ mono U.mkQ_surjective ex dim q⟩

include unique dim in
theorem semisimple (M : Type u) [AddCommGroup M] [Module F M] [Module B M]
    [IsScalarTower F B M] [Module.Finite F M] :
    ∃ (ι : Type u) (_ : Fintype ι), Nonempty ((ι → S) ≃ₗ[B] M) :=
  by_size unique dim _ M (Nat.lt_succ_self _)

include unique dim in
theorem faithful (b : B) (h : ∀ x : S, b • x=0) : b=0 := by
  obtain ⟨ι,_,⟨q⟩⟩ := semisimple unique dim B
  obtain ⟨x,hx⟩ := q.surjective 1
  have e : b • x=0 := funext fun i => h (x i)
  apply_fun q at e
  rwa [map_smul,hx,smul_eq_mul,mul_one,map_zero] at e

end Simples
end HigherReconstruction.D5Contact.Formal.Geometry
