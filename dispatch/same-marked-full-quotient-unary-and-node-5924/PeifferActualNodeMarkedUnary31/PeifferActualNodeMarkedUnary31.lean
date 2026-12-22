import HigherReconstruction.PeifferMarkedFullQuotientUnary31
import HigherReconstruction.PeifferNodeSurface

/-! The arity-one representatives for the original completed node × line.
The quotient uses precisely the standard free projection on R × M, and
the zero part uses the existing chosen section of that same word model. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node

open HHPrimitive PeifferBar.Adjoined FiniteQuotient.Standard
universe u
variable (k : Type u) [Field k] [NeZero (2:k)]

abbrev actualNodeMarkedWords31 := (C (ground k).R (ground k).G).data k

def actualNodeMarkedExistingChoice31 :
    (balanced (actualNodeMarkedWords31 k)).Choice :=
  (ground k).computed.exists_sections.some

def actualNodeMarkedUnary31 (n : ℤ) :
    COS.H (full (actualNodeMarkedWords31 k)) n →ₗ[k]
      MarkedFullCycle31 (actualNodeMarkedWords31 k) n :=
  markedFullUnary31 (actualNodeMarkedWords31 k) (actualNodeMarkedExistingChoice31 k) n

theorem actualNodeMarkedUnary_read31 (n : ℤ) (x : COS.H (full (actualNodeMarkedWords31 k)) n) :
    markedFullCycleClass31 (actualNodeMarkedWords31 k) n (actualNodeMarkedUnary31 k n x) = x :=
  markedFullUnary_read31 (actualNodeMarkedWords31 k) (actualNodeMarkedExistingChoice31 k) n x

theorem actualNodeMarkedUnary_unit31 :
    actualNodeMarkedUnary31 k 0 (markedFullCycleClass31 (actualNodeMarkedWords31 k) 0
      (markedFullCoeffCycle31 (actualNodeMarkedWords31 k) 1)) =
    markedFullCoeffCycle31 (actualNodeMarkedWords31 k) 1 :=
  markedFullUnary_unit31 (actualNodeMarkedWords31 k) (actualNodeMarkedExistingChoice31 k)

#print axioms actualNodeMarkedUnary_read31
#print axioms actualNodeMarkedUnary_unit31
end HigherReconstruction.ResidueDual.Node
