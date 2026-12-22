import HigherReconstruction.PeifferNodeRecovery
import HigherReconstruction.PeifferNodeSurface

/-! # The product of a surface node with a line is recognized from its axis
This applies the conditional geometric theorem to the *actual* fixed
subring and anti-invariant module. See Ground.Recognizes for the full
target and enhancement hypotheses; no special class, choice or orbit
of the target contraction algebra is included in the comparison data. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u v w₁ w₂ w₃ w₄ w₅
variable (k : Type u) [Field k] [NeZero (2:k)]

theorem from_axis :
    Ground.Recognizes.{u,v,w₁,w₂,w₃,w₄,w₅} (ground k) :=
  Ground.recognizes (ground k)

theorem equation {U : Type u} [CommRing U] [Algebra k U]
    (e : Nonempty ((ground k).R ≃ₐ[k] U)) : Nonempty (Surface k ≃ₐ[k] U) :=
  e.map fun m => (presentation k).trans m

#print axioms from_axis
#print axioms equation
end HigherReconstruction.ResidueDual.Node

