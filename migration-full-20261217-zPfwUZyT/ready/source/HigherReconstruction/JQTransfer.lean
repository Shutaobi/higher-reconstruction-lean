import HigherReconstruction.JQLabel

/-!
# The actual h-adjoined basis: the unary marking is bijective in degree zero
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR
open BarTriangular BarCoderivation BarVariation BarMarked
  BarBianchi BarDesuspension BarStageRestriction BarNormalizedDefect
  BarConcreteLifting HHBarMap HHArityCone
open HHPrimitive HHPrimitive.COS
universe u
variable {k R I : Type u} [Field k] [Ring R] [Algebra k R]
  {U : Model k I R}
set_option maxHeartbeats 1100000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 170000

open PeifferLinear PeifferBridge TwoTerm Adjoined
variable {Λ : Type u} [Ring Λ] [Algebra k Λ] (W : HAdjoin.Data k Λ)
  [Nontrivial W.words.fragment.H0]

/-- Keep this as an abbreviation so the external statement has precisely
the actual marked target, and *only* a bare transfer from the source. -/
abbrev Input := Bare ((Adjoined.basis W).model (Adjoined.augmentation W))

namespace Input
variable (s : Input W)

def unaryZero : s.model.zeroLetters ≃ₗ[k] H (full W) 0 :=
  s.atZero (presentation W) (fullH0 W) (tagged W)

theorem marking (x : s.model.zeroLetters) :
    fullH0 W (unaryZero W s x) = s.model.zeroCoordinates x :=
  Bare.marking (presentation W) s (fullH0 W) (tagged W) x

theorem bijective : Function.Bijective s.model.zeroCoordinates :=
  s.coordinates (presentation W) (fullH0 W) (tagged W)

def transfer : NCCR.Transfer (presentation W) :=
  s.labelled (presentation W) (fullH0 W) (tagged W)

theorem read (x : (transfer W s).M.zeroLetters) :
    (transfer W s).M.zeroCoordinates x = fullH0 W (unaryZero W s x) :=
  (marking W s x).symm

#print axioms unaryZero
#print axioms marking
#print axioms bijective
#print axioms transfer
#print axioms read
end Input
end HigherReconstruction.PeifferBar.NCCR
