import HigherReconstruction.HKDepth
import HigherReconstruction.GMFirst
import HigherReconstruction.GMSummand

/-! A genuine central depth-two witness on each actual physical section
summand of the same dual McKay module. It uses the already computed central
regular pair, never three-dimensional gldim or a smooth total space. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
open Edge Disk GenericDoubleRoot Singular Affine Cech BalancedModel
open FiniteQuotient FiniteQuotient.Recognition.Periodic
open Fibre.FibreLift IsLocalRing
attribute [local instance] Disk.Ordered.scalars local_ring noeth Fibre.MF.scalars central_local
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000
universe u

variable {K : Type u} [Field K] [CharZero K]
local notation "S₀" => centralRing K
local notation "x₀" => overRing (0:K) (Local.dy (0:K))
local notation "y₀" => overRing (0:K) (Local.dz (0:K))

theorem originalCentralWeakPair81 :
    Depth.Weak S₀ [y₀,x₀] := by
  have a := central_pair (0:K)
  rw [Depth.Weak,Depth.Weak]
  refine ⟨⟨trivial,?_⟩,?_⟩
  · intro b hb
    rw [Depth.nil] at hb ⊢
    exact a.first (hb.trans (smul_zero x₀).symm)
  · intro b hb
    obtain ⟨r,hr⟩ := (Depth.Trace.member (x:=x₀) _).mp hb
    obtain ⟨q,hq⟩ := a.second b r hr.symm
    exact (Depth.Trace.member (x:=x₀) b).mpr ⟨q,hq⟩

theorem originalCentralPairInMaximal81 :
    ∀ z∈[y₀,x₀], z∈maximalIdeal S₀ := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|h
  · exact central_max (c:=(0:K)) (Local.in_maximal (0:K) _ (by simp))
  · rw [List.mem_singleton] at h
    subst z
    exact central_max (c:=(0:K)) (Local.in_maximal (0:K) _ (by simp))

/-- The equivalence E below is the actual Γ(V₀)→Dual(N) obtained from its
own marked opposite Karmazyn comparison. A finite nonzero literal corner
inherits the computed regular sequence; no depth conclusion is an input. -/
theorem actualCentralPhysicalCornerDepthTwo81
    {N W V : Type u}
    [AddCommGroup N] [Module S₀ N] [AddCommGroup W] [Module S₀ W]
    [AddCommGroup V] [Module S₀ V]
    [Module.Finite S₀ V] [Nontrivial V]
    (E : W ≃ₗ[S₀] Module.Dual S₀ N)
    (inc : V →ₗ[S₀] W) (pr : W →ₗ[S₀] V) (split : pr.comp inc=LinearMap.id) :
    Depth.AtLeast S₀ V 2 := by
  have weak : Depth.Weak (Module.Dual S₀ N) [y₀,x₀] :=
    Depth.Trace.dual_pair (originalCentralWeakPair81 (K:=K))
  have w : Depth.Weak W [y₀,x₀] := Depth.Trace.retract E.toLinearMap E.symm.toLinearMap
    (LinearMap.ext fun _ => E.symm_apply_apply _) _ weak
  have v := Depth.Trace.retract inc pr split _ w
  exact ⟨[y₀,x₀],rfl,originalCentralPairInMaximal81,Depth.Trace.regular_of_weak originalCentralPairInMaximal81 v⟩

#print axioms originalCentralWeakPair81
#print axioms originalCentralPairInMaximal81
#print axioms actualCentralPhysicalCornerDepthTwo81
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
end
