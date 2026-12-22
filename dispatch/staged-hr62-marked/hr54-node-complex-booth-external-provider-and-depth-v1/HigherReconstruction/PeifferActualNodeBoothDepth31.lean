import HigherReconstruction.PeifferNodeDepth
import HigherReconstruction.PeifferNodeSurface

/-! Independently verified geometric admissibility for the original
completed node. The mathematical Booth specialization uses k = ℂ.
Only the depth seam is stated at the underlying general field here;
no Booth comparison or geometric enhancement is an input or conclusion. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient.Recognition.Periodic
universe u

theorem actualNodeBoothDepth31 (k : Type u) [Field k] [NeZero (2:k)] :
    Depth.AtLeast (ground k).R (ground k).R 3 ∧
      Depth.AtLeast (ground k).R (ground k).G 3 := by
  letI : IsLocalRing (Fixed k) := fixed_local k
  obtain ⟨hr, _, hm, _⟩ := (show DepthChart (reflection k) from node_depth k)
  exact ⟨hr, hm⟩

#print axioms actualNodeBoothDepth31
end HigherReconstruction.ResidueDual.Node
