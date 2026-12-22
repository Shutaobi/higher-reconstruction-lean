import HigherReconstruction.IBFree
import HigherReconstruction.IBPair
import HigherReconstruction.IBKernel
import HigherReconstruction.IABound

/-!
# Surface additive classification implies two-dimensional right endomorphism bound
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Central
open IsLocalRing
open scoped Classical
universe u
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 32000
variable {R : Type u} [CommRing R] {U X Y : Type u}
    [AddCommGroup U] [Module R U] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y]
attribute [local instance] right_action
local notation "D" => (Module.End R U)ᵐᵒᵖ


open HigherReconstruction.D5Contact.Formal.Geometry
open Fibre.McKay Fibre.FibreLift Recognition.Periodic Recognition.Periodic.Depth
variable [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R U]
    {V : Type} {A : V → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]

theorem surface_bound (c : Classification R A)
    (j : R →ₗ[R] U) (q : U →ₗ[R] R) (e : ∀ r, q (j r) = r)
    (i : ∀ a, A a →ₗ[R] U) (p : ∀ a, U →ₗ[R] A a)
    (s : ∀ a z, p a (i a z) = z)
    {x y : R} (h : Pair x y U) (hx : x ∈ maximalIdeal R) (hy : y ∈ maximalIdeal R) :
    TwoKernels D := by
  intro n m f
  let L := LinearMap.ker (rep f)
  haveI : Module.Finite R L := Module.Finite.of_injective L.subtype L.subtype_injective
  have d : ∃ l, Form R A L l := by
    rcases subsingleton_or_nontrivial L with z|z
    · haveI := Module.Free.of_subsingleton R L
      exact ⟨[],Form.free _⟩
    · have hm : ∀ a ∈ [y,x], a ∈ maximalIdeal R := by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl
        · exact hy
        · exact hx
      have g := pair_kernel (pair_power h) (pair_power h).first (rep f)
      exact c.decompose _ ⟨[y,x],rfl,hm,Trace.regular_of_weak hm (pair_weak g)⟩
  obtain ⟨l,hl⟩ := d
  haveI : Module.Projective D (U →ₗ[R] L) := form_hom hl j q e i p s
  exact Module.Projective.of_equiv (represented_kernel f)

#print axioms surface_bound

end HigherReconstruction.FiniteQuotient.Central

