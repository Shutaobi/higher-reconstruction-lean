import HigherReconstruction.HHPeriodSupport
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Localization.Module

/-!
# Finite projectives are free over a local ring

We use a cardinal-minimal generating set rather than any assertion about
the support of a stable endomorphism ring. A relation cannot have a unit
coefficient. A splitting then projects this containment onto the kernel
itself, so Nakayama kills that kernel.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z
namespace Support
open scoped Pointwise
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

variable [IsLocalRing R]
local notation "m" => IsLocalRing.maximalIdeal R

theorem small_generators (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    ∃ s : Finset M, Submodule.span R (s : Set M) = ⊤ ∧
      ∀ t : Finset M, Submodule.span R (t : Set M) = ⊤ → s.card ≤ t.card := by
  classical
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R:=R) (M:=M)
  have e : ∃ n : ℕ, ∃ t : Finset M, Submodule.span R (t : Set M) = ⊤ ∧ t.card=n :=
    ⟨s.card,s,hs,rfl⟩
  obtain ⟨t,ht,k⟩ := Nat.find_spec e
  exact ⟨t,ht,fun w hw => k.trans_le (Nat.find_min' e ⟨w,hw,rfl⟩)⟩

theorem minimal_relation {s : Finset M} (hs : Submodule.span R (s : Set M) = ⊤)
    (minimal : ∀ t : Finset M, Submodule.span R (t : Set M) = ⊤ → s.card ≤ t.card)
    {x : s → R} (h : Fintype.linearCombination R (fun a : s => a.val) x = 0)
    (i : s) : x i ∈ m := by
  classical
  rw [IsLocalRing.mem_maximalIdeal]
  intro u
  let w := Submodule.span R ((s.erase i.val) : Set M)
  have z : x i • i.val ∈ w := by
    rw [Fintype.linearCombination_apply,← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
    have j := eq_neg_of_add_eq_zero_left h
    rw [j]
    apply w.neg_mem
    apply Submodule.sum_mem
    intro a ha
    apply w.smul_mem
    apply Submodule.subset_span
    exact Finset.mem_erase.mpr ⟨fun e => (Finset.mem_erase.mp ha).1 (Subtype.ext e),a.property⟩
  have hi : i.val ∈ w := by
    obtain ⟨u,hu⟩ := u
    rw [← hu] at z
    simpa only [smul_smul,Units.inv_mul,one_smul] using w.smul_mem (↑u⁻¹:R) z
  have cov : Submodule.span R (s : Set M) ≤ w := by
    apply Submodule.span_le.mpr
    intro a ha
    by_cases e : a = i.val
    · exact e.symm ▸ hi
    · exact Submodule.subset_span (Finset.mem_erase.mpr ⟨e,ha⟩)
  rw [hs] at cov
  exact (Finset.card_erase_lt_of_mem i.property).not_ge (minimal _ (top_unique cov))

theorem split_ker {P : Type u} [AddCommGroup P] [Module R P] [Module.Finite R P]
    (a : P →ₗ[R] M) (b : M →ₗ[R] P) (e : a.comp b = LinearMap.id)
    (h : LinearMap.ker a ≤ m • (⊤ : Submodule R P)) : LinearMap.ker a = ⊥ := by
  let u := (LinearMap.id : P →ₗ[R] P) - b.comp a
  have eq : LinearMap.range u = LinearMap.ker a := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      have t : a (b (a y)) = a y := LinearMap.congr_fun e (a y)
      change a (y - b (a y)) = 0
      rw [map_sub,t,sub_self]
    · intro hx
      have z : a x = 0 := hx
      exact ⟨x,by change x - b (a x) = x;rw [z,map_zero,sub_zero]⟩
  have fg : (LinearMap.ker a).FG := by
    rw [← eq,← Submodule.map_top]
    exact Module.Finite.fg_top.map u
  apply fg.eq_bot_of_le_jacobson_smul
  have le : m ≤ Ring.jacobson R := by
    rw [← Ideal.jacobson_bot]
    exact IsLocalRing.maximalIdeal_le_jacobson _
  apply le_trans _ (Submodule.smul_mono le le_rfl)
  intro x hx
  have z : a x = 0 := hx
  have t : x ∈ (m • (⊤ : Submodule R P)).map u :=
    ⟨x,h hx,by change x - b (a x) = x;rw [z,map_zero,sub_zero]⟩
  rwa [Submodule.map_smul'',Submodule.map_top,eq] at t

theorem local_free [Module.Finite R M] [Module.Projective R M] : Module.Free R M := by
  classical
  obtain ⟨s,hs,minimal⟩ := small_generators R M
  let a := Fintype.linearCombination R (fun x : s => x.val)
  have surj : Function.Surjective a := by
    apply LinearMap.range_eq_top.mp
    have e : Set.range (fun x : s => x.val) = (s : Set M) := by
      ext x
      exact ⟨fun ⟨v,hv⟩ => hv ▸ v.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
    rw [Fintype.range_linearCombination,e,hs]
  obtain ⟨b,hb⟩ := Module.projective_lifting_property a LinearMap.id surj
  have ker : LinearMap.ker a = ⊥ := by
    refine split_ker a b hb ?_
    intro x hx
    have h : a x = 0 := hx
    have p (i : s) : (Pi.basisFun R s).repr x i ∈ m := by
      simpa using minimal_relation hs minimal h i
    have z := (Pi.basisFun R s).sum_repr x
    rw [← z]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem_smul (p i) Submodule.mem_top
  exact Module.Free.of_equiv (LinearEquiv.ofBijective a ⟨LinearMap.ker_eq_bot.mp ker,surj⟩)

end Support

end HigherReconstruction.Periodic
