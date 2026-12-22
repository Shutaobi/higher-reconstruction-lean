import HigherReconstruction.GLTriple
import HigherReconstruction.GMDepth
import HigherReconstruction.GIModel

/-!
# The actual completed local parameters on the pushforward and its summands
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

/-- We read the parameters from right to left: displacement in Y,
displacement in Z, then t. The last quotient must be nonzero. -/
def MCM (c : K) (T : Type u) [AddCommGroup T] [Module (Local.BaseRing c) T] : Prop :=
  Depth.Regular T [Local.time c,Local.dz c,Local.dy c] ∧
  Depth.AtLeast (Local.BaseRing c) T 3

variable {Γ : Type u} [AddCommGroup Γ] [Module (Local.BaseRing c) Γ]
    [Module.Finite (Local.BaseRing c) Γ]

/-- In particular this tests every nonzero vertex summand, not only
the total column. -/
def AllColumns (c : K) (Γ : Type u) [AddCommGroup Γ] [Module (Local.BaseRing c) Γ] : Prop :=
  ∀ (T : Type u) [AddCommGroup T] [Module (Local.BaseRing c) T] [Nontrivial T]
    (i : T →ₗ[Local.BaseRing c] Γ) (p : Γ →ₗ[Local.BaseRing c] T),
      p.comp i = LinearMap.id → MCM c T

theorem trace_columns (self : Γ ≃ₗ[Local.BaseRing c] Module.Dual (Local.BaseRing c) Γ)
    (van : Subsingleton (Depth.Trace.positive (Local.BaseRing c) 0 Γ)) : AllColumns c Γ := by
  intro T _ _ _ i p hp
  exact Depth.Trace.on_retract self van (Local.depth_three c) (Local.in_maximal c) i p hp

omit [Module K M] [IsScalarTower K (Local.BaseRing c) M] [Module.Finite (Local.BaseRing c) Γ] in
theorem depth_all (h : AllColumns c Γ)
    (i : Local.BaseRing c × M →ₗ[Local.BaseRing c] Γ)
    (p : Γ →ₗ[Local.BaseRing c] Local.BaseRing c × M) (split : p.comp i = LinearMap.id)
    (nf : ¬Module.Free (Local.BaseRing c) M) :
    MCM c Γ ∧ MCM c (Local.BaseRing c × M) ∧ MCM c M := by
  let R := Local.BaseRing c
  haveI : Nontrivial Γ := (show Function.Surjective p from
    fun a => ⟨i a,LinearMap.congr_fun split a⟩).nontrivial
  haveI : Nontrivial M := by
    rcases subsingleton_or_nontrivial M with sub|nt
    · exact (nf (Module.Free.of_subsingleton _ _)).elim
    · exact nt
  refine ⟨h Γ LinearMap.id LinearMap.id rfl,h _ i p split,
    h M (i.comp (LinearMap.inr R R M)) ((LinearMap.snd R R M).comp p) ?_⟩
  apply LinearMap.ext
  intro m
  exact congrArg (LinearMap.snd R R M) (LinearMap.congr_fun split (0,m))

#print axioms trace_columns
#print axioms depth_all

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

