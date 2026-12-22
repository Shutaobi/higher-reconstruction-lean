import HigherReconstruction.D5GeoCechTensor

/-!
# Base change of a bounded Čech endomorphism complex

The augmentation is the map from the ordinary tilting algebra to
the degree-zero endomorphism cochains. Variables E and M n represent
C⁰ and Cⁿ⁺¹, respectively. In particular the zero-degree cycles are
the actual image of the augmented algebra.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Cech
open scoped TensorProduct
open CompletedBarFlatComplex
variable {B : Type*} [CommRing B]


universe u
variable {Λ E : Type*} [AddCommGroup Λ] [AddCommGroup E] [Module B Λ] [Module B E]
  {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module B (M n)]
  {i : Λ →ₗ[B] E} {d₀ : E →ₗ[B] M 0} {d : ∀ n, M n →ₗ[B] M (n+1)}

structure Augmented (i : Λ →ₗ[B] E) (d₀ : E →ₗ[B] M 0)
    (d : ∀ n, M n →ₗ[B] M (n+1)) : Prop where
  inject : Function.Injective i
  zero : Function.Exact i d₀
  one : Function.Exact d₀ (d 0)
  higher : ∀ n, Function.Exact (d n) (d (n+1))

def Bounded (M : ℕ → Type u) := ∃ N, ∀ n, N ≤ n → Subsingleton (M n)

theorem flat_positive (h : Augmented i d₀ d) (bound : Bounded M)
    (terms : ∀ n, Module.Flat B (M n)) (n : ℕ) :
    Module.Flat B (LinearMap.ker (d n)) := by
  obtain ⟨N,hN⟩ := bound
  suffices aux : ∀ k n : ℕ, N ≤ n+k → Module.Flat B (LinearMap.ker (d n)) from
    aux N n (by omega)
  intro k
  induction k with
  | zero =>
    intro j hj
    letI : Module.Flat B (M j) := terms j
    letI : Subsingleton (M j) := hN _ (by omega)
    apply Module.Flat.of_retract (LinearMap.ker (d j)).subtype 0
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _
  | succ k ih =>
    intro j hj
    letI : Module.Flat B (M j) := terms j
    letI : Module.Flat B (LinearMap.ker (d (j+1))) := ih (j+1) (by omega)
    exact descend (h.higher j)

variable (W : Type*) [AddCommGroup W] [Module B W]

theorem pull (h : Augmented i d₀ d) (bound : Bounded M)
    (terms : ∀ n, Module.Flat B (M n)) :
    Augmented (M:=fun n => W ⊗[B] M n) (i.lTensor W) (d₀.lTensor W)
      (fun n => (d n).lTensor W) := by
  have hi (n : ℕ) : Function.Injective ((LinearMap.ker (d n)).subtype.lTensor W) := by
    letI := flat_positive h bound terms (n+1)
    exact tensor_kernel W (h.higher n)
  letI := flat_positive h bound terms 0
  exact ⟨tensor_left W h.zero h.one h.inject,tensor_pair W h.zero h.one (hi 0),
    tensor_pair W h.one (h.higher 0) (hi 1),
    fun n => tensor_pair W (h.higher n) (h.higher (n+1)) (hi (n+2))⟩

theorem complete [Module.Flat B W] (h : Augmented i d₀ d) :
    Augmented (M:=fun n => W ⊗[B] M n) (i.lTensor W) (d₀.lTensor W)
      (fun n => (d n).lTensor W) :=
  ⟨Module.Flat.lTensor_preserves_injective_linearMap _ h.inject,
    Module.Flat.lTensor_exact W h.zero, Module.Flat.lTensor_exact W h.one,
    fun n => Module.Flat.lTensor_exact W (h.higher n)⟩


end Cech

end HigherReconstruction.D5Contact.Formal.Geometry
