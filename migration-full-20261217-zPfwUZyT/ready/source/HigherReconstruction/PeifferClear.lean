import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.RingTheory.Noetherian.Basic

/-! # Clearing denominators on a finite module

The source is module-finite, not necessarily torsion-free; this includes
the final clearing of errors in the kernel of a localization map. Only
the scalar algebra localization is required to be injective.
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u v
variable {T G H Y : Type u} [CommRing T] [AddCommGroup G] [Module T G]
  [AddCommGroup H] [Module T H] [AddCommGroup Y] [Module T Y]
  (S : Submonoid T)

theorem uniform_finite {ι : Type v} (s : Finset ι) (P : T → ι → Prop)
    (stable : ∀ a b i, P a i → P (b*a) i)
    (one : ∀ i, ∃ a : S, P (a:T) i) : ∃ a : S, ∀ i ∈ s, P (a:T) i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨a,ha⟩ := one x
    obtain ⟨b,hb⟩ := ih
    refine ⟨a*b,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|mem
    · rw [Submonoid.coe_mul,mul_comm]
      exact stable _ _ _ ha
    · exact stable _ _ _ (hb _ mem)

theorem uniform_mem [Module.Finite T G] (f : G →ₗ[T] H) (V : Submodule T H)
    (h : ∀ x, ∃ s : S, (s:T) • f x ∈ V) : ∃ a : S, ∀ x, (a:T) • f x ∈ V := by
  obtain ⟨v,hv⟩ := (Module.Finite.fg_top (R:=T) (M:=G))
  obtain ⟨a,ha⟩ := uniform_finite S v (fun c x => c • f x ∈ V)
    (fun c d i hc => by dsimp only; rw [mul_smul]; exact V.smul_mem d hc) h
  refine ⟨a,?_⟩
  have le : Submodule.span T (v : Set G) ≤ V.comap ((a:T) • f) :=
    Submodule.span_le.mpr fun x hx => ha x hx
  rw [hv] at le
  exact fun x => le (Submodule.mem_top : x ∈ (⊤ : Submodule T G))

theorem uniform_zero [Module.Finite T G] (f g : G →ₗ[T] H) (i : H →ₗ[T] Y)
    [IsLocalizedModule S i] (h : ∀ x, i (f x) = i (g x)) :
    ∃ a : S, ∀ x, (a:T) • f x = (a:T) • g x := by
  have hz : ∀ x, ∃ s : S, (s:T) • (f-g) x ∈ (⊥ : Submodule T H) := by
    intro x
    obtain ⟨a,ha⟩ := (IsLocalizedModule.eq_iff_exists S i).mp (h x)
    exact ⟨a,by rw [Submodule.mem_bot,LinearMap.sub_apply,smul_sub,sub_eq_zero]; exact ha⟩
  obtain ⟨a,e⟩ := uniform_mem S (f-g) ⊥ hz
  exact ⟨a,fun x => by
    simpa only [Submodule.mem_bot,LinearMap.sub_apply,smul_sub,sub_eq_zero] using e x⟩

theorem clear [Module.Finite T G] (f : G →ₗ[T] Y) (i : H →ₗ[T] Y)
    [IsLocalizedModule S i] (inj : Function.Injective i) :
    ∃ (s : S) (g : G →ₗ[T] H), ∀ x, i (g x) = (s:T) • f x := by
  have h : ∀ x, ∃ s : S, (s:T) • f x ∈ LinearMap.range i := by
    intro x
    obtain ⟨⟨y,s⟩,e⟩ := IsLocalizedModule.surj S i (f x)
    exact ⟨s,y,e.symm⟩
  obtain ⟨a,ha⟩ := uniform_mem S f _ h
  let g := ((a:T) • f).codRestrict (LinearMap.range i) ha
  let e := LinearEquiv.ofInjective i inj
  refine ⟨a,e.symm.toLinearMap.comp g,fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (g x))

#print axioms clear
#print axioms uniform_zero
end HigherReconstruction.FiniteQuotient

