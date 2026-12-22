import HigherReconstruction.GNRegular
import HigherReconstruction.GMResolve

/-!
# Grothendieck duality with real Ext groups, not an unspecified family
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars
universe u
variable {K : Type u} [Field K] {c : K}
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 3000000
open FiniteQuotient FiniteQuotient.Standard Cech BalancedModel

namespace GeometryMap
variable [CharZero K] {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M]
    [Module K M] [IsScalarTower K (Local.BaseRing c) M]



open FiniteQuotient.Recognition.Periodic
attribute [local instance] local_ring noeth

variable {P Γ : Type u} [AddCommGroup P] [Module (Local.BaseRing c) P]
    [AddCommGroup Γ] [Module (Local.BaseRing c) Γ] [Module.Finite (Local.BaseRing c) Γ]
    {G : ℕ → Type u} [∀ n, AddCommGroup (G n)] [∀ n, Module (Local.BaseRing c) (G n)]
    {d₀ : P →ₗ[Local.BaseRing c] G 0}
    {d : ∀ n, G n →ₗ[Local.BaseRing c] G (n+1)}
    {F : Trace.Frame (Local.BaseRing c) P}
    {H : ∀ n, Trace.Frame (Local.BaseRing c) (G n)}

/-- The named external input: cohomological Grothendieck duality
for a proper map with f!R = O and the trace pairing of the local
endomorphism matrices. The left side is Hom and the positive
cohomology of Hom(P•,R) on the actual free resolution of Γ.
The right side is H⁰ and Hⁿ⁺¹ of the transported Čech cochains;
neither side is assumed concentrated in degree zero. -/
abbrev Proper (F : Trace.Frame (Local.BaseRing c) P)
    (H : ∀ n, Trace.Frame (Local.BaseRing c) (G n))
    (Γ : Type u) [AddCommGroup Γ] [Module (Local.BaseRing c) Γ] [Module.Finite (Local.BaseRing c) Γ]
    (d₀ : P →ₗ[Local.BaseRing c] G 0) (d : ∀ n, G n →ₗ[Local.BaseRing c] G (n+1)) :=
  Trace.ProperDuality F H Γ (fun n => Depth.Trace.cochain (Local.BaseRing c) n Γ) d₀ d

theorem duality_columns {ι : Γ →ₗ[Local.BaseRing c] P}
    (ac : Augmented ι d₀ d) (du : Proper F H Γ d₀ d) :
    (∀ n, Subsingleton (Depth.Trace.cochain (Local.BaseRing c) n Γ)) ∧
    Subsingleton (Depth.Trace.obstruction (Depth.Trace.presentation (Local.BaseRing c) Γ)) ∧
    Function.Surjective (Depth.Trace.presentation (Local.BaseRing c) Γ).i.dualMap ∧
    AllColumns c Γ := by
  have van := Trace.higher_vanish du ac
  have first := Depth.Trace.positive_vanish (Local.BaseRing c) 0 Γ (van 0)
  have all := trace_columns (Trace.globalTrace du ac) first
  rw [Depth.Trace.positive] at first
  exact ⟨van,first,(Depth.Trace.zero_iff _).mp first,all⟩

#print axioms Proper
#print axioms duality_columns

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

