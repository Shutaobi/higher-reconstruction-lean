import HigherReconstruction.PeifferNodeGraphCut

/-! # The actual residual vanishes and the node presentation is recovered -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open Characteristic.K.HExt.Polar
open Periodic (Cat)
universe u v
variable {k I J U G : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J]
  [CommRing U] [Algebra k U] [IsLocalRing U] [IsNoetherianRing U]
  [AddCommGroup G] [Module k G] [Module U G] [IsScalarTower k U G] [Module.Finite U G]
  (c : FiniteQuotient.Corner U G) (θ : c.A k ≃ₐ[k] O k)
  (mcm : FiniteQuotient.Recognition.Periodic.Depth.AtLeast U G 3)
  (roots : HHPrimitive.Block.RootCondition k)
  (A : Split k I J) (dim : Fintype.card I = 4)
  (e : U ≃ₐ[k] TargetRing A.potential)
  (X Y : Cat.World.{u,u+1} k) (i : X.O) (j : Y.O)
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4500

include θ mcm roots dim e in
theorem graph_recovery (D : GraphInput.{u,v} A X Y i j) (p : supportedPath X Y i j)
    (w : Walk A X Y i j D p) :
    SplitProfile A ∧ Nonempty (Surface k ≃ₐ[k] U) := by
  obtain ⟨α,h⟩ := sqrt_neg roots
  obtain ⟨r,v⟩ := graph_count A X Y i j D p h w
  obtain ⟨f⟩ := A.hyp
  let a := A.normalized
  let t := polarTarget a dim (e.trans f)
  obtain ⟨m⟩ := four t.layout dim r v
  have u := t.marked c θ (target_residue e) mcm m
  exact ⟨split_profile A (profile a dim (polar_zero a dim (e.trans f) u) r v),u.2⟩

#print axioms graph_recovery
end HigherReconstruction.ResidueDual.Node.Chart

