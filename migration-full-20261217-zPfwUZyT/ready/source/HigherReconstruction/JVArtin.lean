import Mathlib.RingTheory.Filtration

/-!
An element of a finite central R-algebra need not lie in the image of R.
Use Artin-Rees on the cyclic submodule R⋅1 before contracting the parameter ideal.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport
universe u
variable {R D : Type u} [CommRing R] [Ring D] [Algebra R D]
  [IsNoetherianRing R] [Module.Finite R D]
set_option maxHeartbeats 420000

/-- If the image of a base element is a multiple of t in D, a power of that
element is a multiple of t in R modulo the annihilator. This includes D=0. -/
theorem contract {r t : R} {x : D} (e : algebraMap R D r = t • x) :
    r ∈ (Module.annihilator R D ⊔ Ideal.span {t}).radical := by
  let I : Ideal R := Ideal.span {t}
  let U : Submodule R D := Submodule.span R {1}
  have ti : t ∈ I := Ideal.mem_span_singleton_self t
  have ou : (1 : D) ∈ U := Submodule.mem_span_singleton_self (1 : D)
  obtain ⟨c,h⟩ := Ideal.exists_pow_inf_eq_pow_smul I U
  have mem : r^(1+c) • (1 : D) ∈ I^(1+c) • (⊤ : Submodule R D) ⊓ U := by
    constructor
    · have p : r^(1+c) • (1 : D) = t^(1+c) • x^(1+c) := by
        rw [Algebra.smul_def, mul_one, map_pow, e, smul_pow]
      rw [p]
      have pt : t ^ (1+c) ∈ I ^ (1+c) := Ideal.pow_mem_pow ti _
      have px : x ^ (1+c) ∈ (⊤ : Submodule R D) := Submodule.mem_top
      exact Submodule.smul_mem_smul pt px
    · exact U.smul_mem _ ou
  rw [h (1+c) (Nat.le_add_left c 1), Nat.add_sub_cancel, pow_one] at mem
  have m : r^(1+c) • (1 : D) ∈ I • U :=
    (Submodule.smul_mono (le_refl I) (show I ^ c • (⊤ : Submodule R D) ⊓ U ≤ U from inf_le_right)) mem
  obtain ⟨b,hb,hb'⟩ := Submodule.mem_smul_span_singleton.mp m
  rw [Algebra.smul_def,Algebra.smul_def,mul_one,mul_one] at hb'
  refine ⟨1+c,Submodule.mem_sup.mpr ⟨_,?_,b,hb,sub_add_cancel _ _⟩⟩
  exact Module.mem_annihilator.mpr fun y => by
    rw [Algebra.smul_def,map_sub,hb',sub_self,zero_mul]

#print axioms contract
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport
