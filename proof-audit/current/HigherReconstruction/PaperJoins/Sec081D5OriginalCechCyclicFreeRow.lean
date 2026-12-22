import HigherReconstruction.GKExtended
import HigherReconstruction.D5GeoCompletedChartExtracted
import Mathlib.Algebra.Exact
import Mathlib.LinearAlgebra.Dual.Defs

set_option autoImplicit false

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
open Moment Moment.Transfer
universe u v w

/-- For the fixed augmentation i, lift actual restrictions of ι₀ ∘ s
using exactness at Čech degree zero. Their free-row readings generate
the dual of the fibre. The cocycles and their chart readings involve
no choice of a preimage under i and no comparison i = κ. -/
theorem originalCechCyclicFreeRow22
    {K Γ E M : Type u} [Field K] [Ring Γ] [Ring E] [AddCommGroup M]
    [Algebra (Cartan K) Γ] [Algebra (Ambient K) Γ] [Algebra (Ambient K) E]
    [Module (Ambient K) M] {b : Weyl.Vec (Cartan K)}
    (T : Extending.Extended b Γ) (i : Γ →ₐ[Ambient K] E)
    (d₀ : E →ₗ[Ambient K] M)
    (exact₀ : Function.Exact (fun a : Γ => i a) (fun e : E => d₀ e))
    {k W : Type v} [Field k] [AddCommGroup W] [Module k W]
    (ev : E →+* Module.End k W) (π₀ : Module.Dual k W) (ι₀ : k →ₗ[k] W)
    (split₀ : ∀ t : k, π₀ (ι₀ t) = t)
    (freeMark : ev (i (T.E none)) = ι₀.comp π₀)
    {G : Type w} (value : G → Module.Dual k W) (rankOne : G → E)
    (closed : ∀ s : G, d₀ (rankOne s) = 0)
    (read : ∀ s : G, ev (rankOne s) = ι₀.comp (value s))
    (globallyGenerated : Submodule.span k (Set.range value) = ⊤) :
    π₀.comp (ev (i (T.E none))) = π₀ ∧
      Submodule.span k (Set.range (fun a : Γ => π₀.comp (ev (i a)))) = ⊤ := by
  have marked : π₀.comp (ev (i (T.E none))) = π₀ := by
    apply LinearMap.ext
    intro x
    exact (congrArg (fun f : Module.End k W => π₀ (f x)) freeMark).trans (split₀ (π₀ x))
  have contains : Set.range value ⊆ Set.range (fun a : Γ => π₀.comp (ev (i a))) := by
    rintro _ ⟨s,rfl⟩
    obtain ⟨a,ha⟩ := (exact₀ (rankOne s)).mp (closed s)
    refine ⟨a, ?_⟩
    apply LinearMap.ext
    intro x
    calc
      π₀ (ev (i a) x) = π₀ (ev (rankOne s) x) :=
        congrArg (fun e : E => π₀ (ev e x)) ha
      _ = π₀ (ι₀ (value s x)) :=
        congrArg (fun f : Module.End k W => π₀ (f x)) (read s)
      _ = value s x := split₀ _
  refine ⟨marked,top_unique ?_⟩
  calc
    (⊤ : Submodule k (Module.Dual k W)) = Submodule.span k (Set.range value) :=
      globallyGenerated.symm
    _ ≤ _ := Submodule.span_mono contains

#print axioms originalCechCyclicFreeRow22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
