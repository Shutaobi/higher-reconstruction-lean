import HigherReconstruction.PeifferNodeRestricted
import HigherReconstruction.PeifferNodeGeometry
import HigherReconstruction.PeifferNodeSingular

/-! # Completed node application with the direct residual criterion -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open D5Contact.Formal.Geometry.Height FiniteQuotient IsLocalRing
universe u v
attribute [local instance] fixed_local
variable (k : Type u) [Field k] [NeZero (2:k)]
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000

theorem by_jets : Ground.UsesJets.{u,v} (ground k) :=
  Ground.usesJets (ground k) (presentation k) (right_bound k) (sign_ready k)

/-- No stabilized family or SectionTwo package is requested by this version. -/
structure NodeCase : Prop where
  equation : Nonempty (Surface k ≃ₐ[k] (ground k).R)
  normal : Normal (Triple k) → Normal (ground k).R
  modifying : Modifying (reflection k)
  generic : Sing.ParameterRule k → RingHom.ker (reflection k).axis ∈ Sing.Locus k
  singular : Sing.ParameterRule k → maximalIdeal (Fixed k) ∈ Sing.Locus k
  support : Sing.ParameterRule k → DimensionAtMostOne (Sing.Locus k)
  free : Sing.ParameterRule k → FreeOff (reflection k).anti (Sing.Locus k)
  sections : Cech.Sections (reflection k) (Cech.formalS k)
  cech : Cech.First (reflection k) (Cech.formalS k)
  recovery : Ground.UsesJets.{u,v} (ground k)

theorem node_case : NodeCase.{u,v} k :=
  ⟨⟨presentation k⟩,node_normal k,node_modifying k,Sing.generic_singular,
    Sing.point_singular,Sing.singular_dimension,Sing.free_off,
    Cech.formal_chart.1,Cech.formal_chart.2,by_jets k⟩

#print axioms by_jets
#print axioms node_case
end HigherReconstruction.ResidueDual.Node
