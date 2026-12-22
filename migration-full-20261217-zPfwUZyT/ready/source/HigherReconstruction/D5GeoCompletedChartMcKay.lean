import HigherReconstruction.D5GeoCompletedChartRankFrame
import HigherReconstruction.D5GeoCompletedChartCorners
import HigherReconstruction.GHNonfree
import HigherReconstruction.GKExtended
import HigherReconstruction.GJLabels
import HigherReconstruction.GLTriple

/-! A single basic frame on the common marked central algebra suffices
at all arcs. The lift is detected by the closed-point dimensions of
the projective columns and Nakayama on the finite germ algebra. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
open Edge Disk GenericDoubleRoot Singular Affine Cech BalancedModel
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic
open Affine.ChartLift
open scoped TensorProduct
universe u
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
attribute [local instance] Disk.Ordered.scalars local_ring noeth Fibre.MF.scalars
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule

variable {K : Type u} [Field K] [CharZero K] [Algebra (Cartan K) (Base K)]
    (c : K) (mark : algebraMap (Cartan K) (Base K) = Affine.parameter c)
    {Γ : Type u} [Ring Γ] [Algebra (Cartan K) Γ] [Algebra (Ambient K) Γ]
    [IsScalarTower (Cartan K) (Ambient K) Γ]
    [Algebra (Surface c) (Base K ⊗[Cartan K] Γ)]
    [IsScalarTower (Base K) (Surface c) (Base K ⊗[Cartan K] Γ)]
    (h : OnCoordinates c Γ)
local notation "R" => Local.BaseRing c
local notation "Z" => centralRing K
local notation "W" => (R ⊗[Surface c] (Base K ⊗[Cartan K] Γ))
local notation "F" => (Z ⊗[Ambient K] Γ)

include mark h in
theorem marked_original (x : Γ) :
    ((actualPointed c mark h).reduction).red (both c x) = (1:Z) ⊗ₜ[Ambient K] x :=
  (actualPointed c mark h).original x

include mark h in
theorem common_mckay (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ)
    [Module.Finite R W]
    (basic : Summands.Basic (fun i => (1:Z) ⊗ₜ[Ambient K] T.E i)) :
    Restriction.McKay (both c ∘ T.E) := by
  let p := (actualPointed c mark h).reduction
  let r : W →+* F := p.red
  have read : r ∘ (both c ∘ T.E) = fun i => (1:Z) ⊗ₜ[Ambient K] T.E i :=
    funext (fun i => marked_original c mark h (T.E i))
  have ht : Local.time c ∈ IsLocalRing.maximalIdeal R :=
    Local.in_maximal c _ List.mem_cons_self
  have hk : ∀ x : W, r x = 0 ↔ ∃ y : W, Local.time c • y = x := p.kernel
  refine ⟨?_,finite_frame («R»:=R) (A:=W) (D:=F) ht r hk (both c ∘ T.E)
    (fun i => (1:Z) ⊗ₜ[Ambient K] T.E i) basic read⟩
  intro i
  change originalSection c (T.E i) * originalSection c (T.E i) = originalSection c (T.E i)
  rw [←map_mul,T.ortho,if_pos rfl]

#print axioms marked_original
#print axioms common_mckay
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
