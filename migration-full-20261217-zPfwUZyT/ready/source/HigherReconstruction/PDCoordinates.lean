import HigherReconstruction.PDWeak
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite-dimensional continuous quotients of an arbitrary weak dual

No countability assumption. The family of restrictions to finite
subsets of any chosen basis is a cofinal neighbourhood basis.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

variable {I J : Type u}
open scoped Classical

namespace Rect

variable (b : Module.Basis I k V)

def cut (s : Finset I) : Dual k V →ₗ[k] (s → k) :=
  LinearMap.pi (fun i => Module.Dual.eval k V (b i.val))

theorem cut_apply (s : Finset I) (f : Dual k V) (i : s) :
    cut b s f i = f (b i.val) := rfl

theorem cut_onto (s : Finset I) : Function.Surjective (cut b s) := by
  intro g
  refine ⟨b.constr k (fun i => if h : i ∈ s then g ⟨i,h⟩ else 0),?_⟩
  funext i
  rw [cut_apply,b.constr_basis,dif_pos i.property]

theorem finitely_controlled (t : Finset V) :
    ∃ s : Finset I, ∀ f g : Dual k V, cut b s f = cut b s g → ∀ x ∈ t, f x = g x := by
  let s := t.biUnion (fun x => (b.repr x).support)
  refine ⟨s,?_⟩
  intro f g he x hx
  have h (i : I) (hi : i ∈ (b.repr x).support) : f (b i) = g (b i) :=
    congrFun he (⟨i,Finset.mem_biUnion.mpr ⟨x,hx,hi⟩⟩ : s)
  calc
    f x = (b.constr k (fun i => f (b i))) x := by rw [b.constr_self]
    _ = (b.constr k (fun i => g (b i))) x := by
      rw [b.constr_apply,b.constr_apply,Finsupp.sum,Finsupp.sum]
      exact Finset.sum_congr rfl (fun i hi => congrArg ((b.repr x i) • ·) (h i hi))
    _ = g x := by rw [b.constr_self]

theorem cut_continuous (s : Finset I) :
    @Continuous _ _ (weak k V) ⊥ (cut b s) := by
  rw [←finite_eq,continuous_def]
  intro U _ f hf
  refine ⟨s.image b,fun g h => ?_⟩
  change cut b s g ∈ U
  have he : cut b s g = cut b s f := by
    funext i; exact h _ (Finset.mem_image_of_mem b i.property)
  rw [he]; exact hf

theorem weak_iff (U : Set (Dual k V)) :
    @IsOpen _ (weak k V) U ↔ ∀ f ∈ U, ∃ s : Finset I,
      ∀ g, cut b s g = cut b s f → g ∈ U := by
  rw [←finite_eq]
  constructor
  · intro h f hf
    obtain ⟨t,ht⟩ := h f hf
    obtain ⟨s,hs⟩ := finitely_controlled b t
    exact ⟨s,fun g he => ht g (hs g f he)⟩
  · intro h f hf
    obtain ⟨s,hs⟩ := h f hf
    refine ⟨s.image b,fun g hg => hs g ?_⟩
    funext i; exact hg _ (Finset.mem_image_of_mem b i.property)

theorem cofinal (U : Submodule k (Dual k V)) (hu : @IsOpen _ (weak k V) (U:Set _)) :
    ∃ s : Finset I, LinearMap.ker (cut b s) ≤ U := by
  obtain ⟨s,hs⟩ := (weak_iff b _).mp hu 0 U.zero_mem
  exact ⟨s,fun f hf => hs f ((LinearMap.mem_ker.mp hf).trans (map_zero _).symm)⟩

def quotient (s : Finset I) : (Dual k V ⧸ LinearMap.ker (cut b s)) ≃ₗ[k] (s → k) :=
  (cut b s).quotKerEquivOfSurjective (cut_onto b s)

theorem finite (s : Finset I) :
    FiniteDimensional k (Dual k V ⧸ LinearMap.ker (cut b s)) :=
  Module.Finite.of_surjective (quotient b s).symm.toLinearMap (quotient b s).symm.surjective

theorem cut_open (s : Finset I) : @IsOpen _ (weak k V) (LinearMap.ker (cut b s) : Set _) := by
  apply (weak_iff b _).mpr
  intro f hf
  exact ⟨s,fun g hg => LinearMap.mem_ker.mpr (hg.trans (LinearMap.mem_ker.mp hf))⟩

#print axioms cofinal
#print axioms finite
#print axioms cut_open
end Rect
end HigherReconstruction.PCDual

