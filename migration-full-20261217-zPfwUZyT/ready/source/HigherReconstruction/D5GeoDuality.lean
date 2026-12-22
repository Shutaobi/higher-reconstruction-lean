import HigherReconstruction.D5GeoFrame
import HigherReconstruction.D5GeoSelfDual

/-!
# Crepant duality on the Čech complex (lines 3422–3439)

The explicit external comparison is Grothendieck duality for the proper
map with f!R ≅ O, read in each cohomological degree. Its RHS uses local
matrix-dual cochains and need not be assumed concentrated in degree zero.
Neither a self-duality nor reflexivity nor Ext-vanishing of the global
module is supplied as input.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Trace
open Cech Module
universe u
variable {R P Γ : Type u} [CommRing R] [AddCommGroup P] [Module R P]
  [AddCommGroup Γ] [Module R Γ]
  {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
  (F : Frame R P) (G : ∀ n, Frame R (M n))
  {i : Γ →ₗ[R] P} {d₀ : P →ₗ[R] M 0} {d : ∀ n, M n →ₗ[R] M (n+1)}

abbrev ZeroCycles {N : Type u} [AddCommGroup N] [Module R N]
    (F : Frame R P) (H : Frame R N) (d₀ : P →ₗ[R] N) :=
  LinearMap.ker (transport F.trace H.trace d₀)

def traceSections (h : Augmented i d₀ d) : Γ →ₗ[R] ZeroCycles F (G 0) d₀ :=
  (F.trace.toLinearMap.comp i).codRestrict _ fun x => by
    rw [LinearMap.mem_ker]
    change (G 0).trace (d₀ (F.trace.symm (F.trace (i x)))) = 0
    rw [F.trace.symm_apply_apply,(h.zero _).mpr ⟨x,rfl⟩,map_zero]

theorem section_bijective (h : Augmented i d₀ d) : Function.Bijective (traceSections F G h) := by
  constructor
  · intro x y e
    exact h.inject (F.trace.injective (congrArg Subtype.val e))
  · intro y
    have hy : (G 0).trace (d₀ (F.trace.symm y.val)) = 0 := y.property
    rw [map_eq_zero_iff _ (G 0).trace.injective] at hy
    obtain ⟨x,hx⟩ := (h.zero _).mp hy
    refine ⟨x,Subtype.ext ?_⟩
    change F.trace (i x) = y.val
    rw [hx,F.trace.apply_symm_apply]

/-- Positive n indexes Ext^(n+1), not Ext^n. -/
structure ProperDuality (F : Frame R P) (G : ∀ n, Frame R (M n))
    (Γ : Type u) [AddCommGroup Γ] [Module R Γ] (ExtPositive : ℕ → Type*)
    (d₀ : P →ₗ[R] M 0) (d : ∀ n, M n →ₗ[R] M (n+1)) where
  zero : Dual R Γ ≃ₗ[R] ZeroCycles F (G 0) d₀
  higher : ∀ n, ExtPositive n ≃ dualCoh F G d₀ d n

variable {F G} {ExtPositive : ℕ → Type*} (D : ProperDuality F G Γ ExtPositive d₀ d)
  (h : Augmented i d₀ d)

def globalTrace (D : ProperDuality F G Γ ExtPositive d₀ d) (h : Augmented i d₀ d) :
    Γ ≃ₗ[R] Dual R Γ :=
  (LinearEquiv.ofBijective _ (section_bijective F G h)).trans D.zero.symm

include D h

theorem higher_vanish (n : ℕ) : Subsingleton (ExtPositive n) :=
  (D.higher n).subsingleton_congr.mpr (acyclic F G d₀ d h n)

theorem global_reflexive [Module.Finite R Γ] : Module.IsReflexive R Γ :=
  reflexive (globalTrace D h)

end Trace

end HigherReconstruction.D5Contact.Formal.Geometry
