import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Simple modules over a centrally finite algebra

It suffices that I is contained in the Jacobson radical of the centre
base Z and that every class in Z/I is represented by a scalar in k.
Neither completeness nor a right-finiteness assumption on H^i(Q) is
needed here. We derive finite dimensionality also for right simples by
passing to the ordinary opposite of R=H^0(Q).
-/
namespace HigherReconstruction.HHSemi
open scoped Pointwise
noncomputable section
variable {k Z R V : Type*} [Field k] [CommRing Z] [Ring R]
    [Algebra k Z] [Algebra k R] [Algebra Z R] [IsScalarTower k Z R]
    [AddCommGroup V] [Module k V]

theorem cyclic_finite (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]
    [IsSimpleModule R V] : Module.Finite R V := by
  letI := IsSimpleModule.nontrivial R V
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  let f : R →ₗ[R] V := { toFun r := r • x
                         map_add' r s := add_smul r s x
                         map_smul' a r := mul_smul a r x }
  apply Module.Finite.of_surjective f
  apply LinearMap.range_eq_top.mp
  apply (eq_bot_or_eq_top _).resolve_left
  intro e
  apply hx
  have h := (Submodule.eq_bot_iff _).mp e (f 1) (LinearMap.mem_range_self f 1)
  exact (one_smul R x).symm.trans h

theorem central_kill (R : Type*) [Ring R] [Algebra Z R]
    [Module R V] [Module Z V] [IsScalarTower Z R V] [Module.Finite Z V] [IsSimpleModule R V]
    (I : Ideal Z) (hi : I ≤ Ideal.jacobson ⊥) (r : Z) (hr : r ∈ I) (x : V) :
    r • x = 0 := by
  letI := IsSimpleModule.nontrivial R V
  let f : V →ₗ[R] V := {
    toFun y := r • y
    map_add' _ _ := smul_add _ _ _
    map_smul' a y := by
      change r • (a • y) = a • (r • y)
      rw [← IsScalarTower.algebraMap_smul R r, ← IsScalarTower.algebraMap_smul R r,
        ← mul_smul, ← mul_smul, Algebra.commutes] }
  have ne : LinearMap.range f ≠ ⊤ := by
    intro h
    apply top_ne_bot (α:=Submodule Z V)
    rw [Ideal.jacobson_bot] at hi
    apply Module.Finite.fg_top.eq_bot_of_le_jacobson_smul
    intro y _
    obtain ⟨z,rfl⟩ := LinearMap.range_eq_top.mp h y
    exact Submodule.smul_mem_smul (hi hr) (Submodule.mem_top : z ∈ (⊤:Submodule Z V))
  exact (Submodule.eq_bot_iff _).mp ((eq_bot_or_eq_top _).resolve_right ne)
    (f x) (LinearMap.mem_range_self _ _)

theorem simple_finite (k R V : Type*) [Field k] [Ring R] [AddCommGroup V] [Module k V]
    [Algebra k Z] [Algebra k R] [Algebra Z R] [IsScalarTower k Z R] [Module.Finite Z R]
    [Module R V] [IsScalarTower k R V] [IsSimpleModule R V]
    (I : Ideal Z) (hi : I ≤ Ideal.jacobson ⊥)
    (res : Function.Surjective (algebraMap k (Z ⧸ I))) : FiniteDimensional k V := by
  letI : Module Z V := Module.compHom V (algebraMap Z R)
  letI : IsScalarTower Z R V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI := cyclic_finite R V
  haveI := Module.Finite.trans R V (R:=Z)
  have scalar : ∀ (z : Z) (x : V), ∃ c : k, z • x = c • x := by
    intro z x
    obtain ⟨c,hc⟩ := res (Ideal.Quotient.mk I z)
    change Ideal.Quotient.mk I (algebraMap k Z c) = Ideal.Quotient.mk I z at hc
    have h := central_kill R I hi _ (Ideal.Quotient.eq.mp hc.symm) x
    rw [sub_smul,sub_eq_zero] at h
    refine ⟨c,h.trans ?_⟩
    change (algebraMap Z R (algebraMap k Z c)) • x = _
    rw [← IsScalarTower.algebraMap_apply k Z R,IsScalarTower.algebraMap_smul]
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R:=Z) (M:=V)
  let L := Submodule.span k (Set.range s)
  let P : Submodule Z V := {
    carrier := L
    zero_mem' := L.zero_mem
    add_mem' := L.add_mem
    smul_mem' := by
      intro z x hx
      obtain ⟨c,e⟩ := scalar z x
      rw [e]
      exact L.smul_mem c hx }
  have incl : (⊤:Submodule Z V) ≤ P := by
    rw [← hs]
    exact Submodule.span_le.mpr (fun x hx => Submodule.subset_span hx)
  have eq : L = ⊤ := top_unique fun x _ => incl (Submodule.mem_top (x:=x))
  exact ⟨eq ▸ Submodule.fg_span (Set.finite_range s)⟩

theorem simple_right_finite (k R V : Type*) [Field k] [Ring R] [AddCommGroup V] [Module k V]
    [Algebra k Z] [Algebra k R] [Algebra Z R] [IsScalarTower k Z R] [Module.Finite Z R]
    [Module Rᵐᵒᵖ V] [IsScalarTower k Rᵐᵒᵖ V] [IsSimpleModule Rᵐᵒᵖ V]
    (I : Ideal Z) (hi : I ≤ Ideal.jacobson ⊥)
    (res : Function.Surjective (algebraMap k (Z ⧸ I))) : FiniteDimensional k V :=
  simple_finite k Rᵐᵒᵖ V I hi res

theorem local_right_finite (k Z R V : Type*) [Field k] [CommRing Z] [IsLocalRing Z]
    [Ring R] [AddCommGroup V] [Module k V]
    [Algebra k Z] [Algebra k R] [Algebra Z R] [IsScalarTower k Z R] [Module.Finite Z R]
    [Module Rᵐᵒᵖ V] [IsScalarTower k Rᵐᵒᵖ V] [IsSimpleModule Rᵐᵒᵖ V]
    (res : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z))) :
    FiniteDimensional k V :=
  simple_right_finite k R V (IsLocalRing.maximalIdeal Z)
    (IsLocalRing.maximalIdeal_le_jacobson ⊥) res

end
end HigherReconstruction.HHSemi
