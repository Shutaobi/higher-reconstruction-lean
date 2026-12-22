import HigherReconstruction.PeifferNodeModifying
import HigherReconstruction.PeifferNodeNormality
import HigherReconstruction.PeifferNodeCechFormal
import HigherReconstruction.PeifferKoszulNode

/-! # Combined geometry checks and reconstruction for the actual node
The geometric calculations are kept separate from the algebraic route:
normality of the ambient disk is not needed by the sign argument. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open D5Contact.Formal.Geometry.Height FiniteQuotient
universe u v w₁ w₂ w₃ w₄ w₅
attribute [local instance] fixed_local
variable (k : Type u) [Field k] [NeZero (2:k)]
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000

structure Verified : Prop where
  equation : Nonempty (Surface k ≃ₐ[k] (ground k).R)
  normal : Normal (Triple k) → Normal (ground k).R
  modifying : Modifying (reflection k)
  axis : DimensionAtMostOne (reflection k).singular
  free : FreeOff (reflection k).anti (reflection k).singular
  sections : Cech.Sections (reflection k) (Cech.formalS k)
  cech : Cech.First (reflection k) (Cech.formalS k)
  recovery : Ground.UsesKoszul.{u,v,w₁,w₂,w₃,w₄,w₅} (ground k)

theorem geometry : Verified.{u,v,w₁,w₂,w₃,w₄,w₅} k :=
  ⟨⟨presentation k⟩,node_normal k,node_modifying k,(nodeLocus k).dim,
    (nodeLocus k).regular,Cech.formal_chart.1,Cech.formal_chart.2,by_sign k⟩

#print axioms geometry
end HigherReconstruction.ResidueDual.Node
