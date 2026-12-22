import HigherReconstruction.PeifferNodeTails
import HigherReconstruction.DiagonalSelectedTwIntrinsic
import HigherReconstruction.PeifferNodeSurface

/-! The original completed node's strict prime-chain dimension is three.
The archived three-step lower flag and cubic upper bound are transported
by the exact equivalence of the two chain predicates. No Krull-dimension
or other external hypothesis is needed for this conversion. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node

variable (k : Type) [Field k] [NeZero (2:k)]

theorem actualNodeFixedPrimeDimension31 :
    PrimeGrowth.Hypersurface.Dimension (Fixed k) 3 :=
  (PrimeGrowth.Hypersurface.three_chains (A := Fixed k)).mpr (node_dimension k)

theorem actualNodeBoothPrimeDimension31 :
    PrimeGrowth.Hypersurface.Dimension (ground k).R 3 :=
  actualNodeFixedPrimeDimension31 k

#print axioms actualNodeFixedPrimeDimension31
#print axioms actualNodeBoothPrimeDimension31
end HigherReconstruction.ResidueDual.Node
