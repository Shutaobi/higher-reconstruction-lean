import HigherReconstruction.PeifferOrdRecognition
import HigherReconstruction.PeifferNodeConclusion

/-! # The actual node: no separate Ext or finite-projective-resolution bound -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u v w₁ w₂ w₃ w₄ w₅
variable (k : Type u) [Field k] [NeZero (2:k)]

theorem ordinary_axis :
    Ground.UsesSyzygies.{u,v,w₁,w₂,w₃,w₄,w₅} (ground k) :=
  Ground.usesSyzygies (ground k)

#print axioms ordinary_axis
end HigherReconstruction.ResidueDual.Node

