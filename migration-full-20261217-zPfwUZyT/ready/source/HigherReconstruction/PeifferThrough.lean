import HigherReconstruction.PeifferCorner
import Mathlib.Data.Fintype.BigOperators

/-! # Stable endomorphisms as an independent quotient by finite-free factorizations -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable {T M : Type u} [CommRing T] [AddCommGroup M] [Module T M]

def Through (z : Module.End T M) : Prop :=
  ∃ (ι : Type u) (_ : Fintype ι) (f : ι → M →ₗ[T] T) (v : ι → M),
    ∀ x, ∑ i, f i x • v i = z x

def ViaFree (z : Module.End T M) : Prop :=
  ∃ (F : Type u) (_ : AddCommGroup F) (_ : Module T F) (_ : Module.Free T F)
    (_ : Module.Finite T F) (f : M →ₗ[T] F) (g : F →ₗ[T] M), ∀ x, g (f x) = z x

theorem through_iff (z : Module.End T M) : Through z ↔ ViaFree z := by
  constructor
  · rintro ⟨ι,hι,f,v,h⟩
    let g : (ι → T) →ₗ[T] M := ∑ i, (LinearMap.proj i).smulRight (v i)
    refine ⟨ι → T,inferInstance,inferInstance,inferInstance,inferInstance,LinearMap.pi f,g,?_⟩
    intro x
    rw [← h]
    simp [g,LinearMap.sum_apply]
  · rintro ⟨F,_,_,_,_,f,g,h⟩
    let b := Module.Free.chooseBasis T F
    refine ⟨Module.Free.ChooseBasisIndex T F,inferInstance,
      fun i => (b.coord i).comp f,fun i => g (b i),?_⟩
    intro x
    calc
      _ = g (∑ i, b.repr (f x) i • b i) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => (map_smul g _ _).symm
      _ = _ := by rw [b.sum_repr,h]

namespace Through
theorem zero : Through (0 : Module.End T M) :=
  ⟨PUnit,inferInstance,fun _ => 0, fun _ => 0, by simp⟩

theorem oneTerm (z : Module.End T M) (f : M →ₗ[T] T) (v : M)
    (e : ∀ x, z x = f x • v) : Through z :=
  ⟨PUnit,inferInstance,fun _ => f, fun _ => v,fun x => by simp [e x]⟩

theorem add {a b : Module.End T M} (ha : Through a) (hb : Through b) : Through (a+b) := by
  obtain ⟨ι,_,f,v,h⟩ := ha
  obtain ⟨κ,_,g,w,e⟩ := hb
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim f g,Sum.elim v w,fun x => ?_⟩
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (h x) (e x)

theorem left (a : Module.End T M) {b : Module.End T M} (hb : Through b) : Through (a*b) := by
  obtain ⟨ι,hi,f,v,h⟩ := hb
  refine ⟨ι,hi,f,fun i => a (v i),fun x => ?_⟩
  change _ = a (b x)
  rw [← h,map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul a _ _).symm

theorem right {a : Module.End T M} (b : Module.End T M) (ha : Through a) : Through (a*b) := by
  obtain ⟨ι,hi,f,v,h⟩ := ha
  exact ⟨ι,hi,fun i => (f i).comp b,v,fun x => h (b x)⟩
end Through

def freeIdeal (T M : Type u) [CommRing T] [AddCommGroup M] [Module T M] : Ideal (Module.End T M) where
  carrier := {z | Through z}
  zero_mem' := Through.zero
  add_mem' := Through.add
  smul_mem' := fun z _ => Through.left z

instance : (freeIdeal T M).IsTwoSided where
  mul_mem_of_left := fun z h => Through.right z h

abbrev Stable (T M : Type u) [CommRing T] [AddCommGroup M] [Module T M] :=
  Module.End T M ⧸ freeIdeal T M

theorem stable_zero (z : Module.End T M) :
    Ideal.Quotient.mk (freeIdeal T M) z = 0 ↔ ViaFree z :=
  Ideal.Quotient.eq_zero_iff_mem.trans (through_iff z)

#print axioms through_iff
#print axioms stable_zero
end HigherReconstruction.FiniteQuotient

