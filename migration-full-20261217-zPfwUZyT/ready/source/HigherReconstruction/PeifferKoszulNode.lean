import HigherReconstruction.PeifferKoszulGround
import HigherReconstruction.PeifferNodeActual

/-! # Actual completed surface node × line, without source Matlis or IW inputs
No category or enhancement input is folded into the sign calculation. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient FiniteQuotient.Standard PeifferBar.Adjoined
universe u v w₁ w₂ w₃ w₄ w₅
attribute [local instance] neActual Corner.finite Reflection.ownAlgebra
variable (k : Type u) [Field k] [NeZero (2:k)]
set_option maxHeartbeats 1500000

theorem sign_ready : Ready ((C (ground k).R (ground k).G).data k) :=
  ready_of_axes (W:=((C (ground k).R (ground k).G).data k))
    (Reflection.auslander (axes k)) (axes k) (Reflection.stable_axis k) (third_series k)

theorem by_sign :
    Ground.UsesKoszul.{u,v,w₁,w₂,w₃,w₄,w₅} (ground k) :=
  Ground.usesKoszul (ground k) (right_bound k) (sign_ready k)

#print axioms sign_ready
#print axioms by_sign
end HigherReconstruction.ResidueDual.Node
