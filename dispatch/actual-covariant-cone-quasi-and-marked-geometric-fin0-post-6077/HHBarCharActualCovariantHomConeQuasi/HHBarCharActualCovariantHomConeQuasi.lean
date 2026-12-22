import HigherReconstruction.HHBarCharActualCovariantHomConeChain
import HigherReconstruction.HHBarCharActualCovariantConeGradedEquiv
import HigherReconstruction.DiagonalConeSlide

/-! The chain comparison and the exact graded inverse are independent
inputs to the named quasi-isomorphism criterion. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle

universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
variable {P M N : ModuleR Q} (f : Natural M N)

theorem actualCovariantHomConeChain_bijective (m : ℤ) :
    Function.Bijective ((actualCovariantHomConeChain (P:=P) f).app m) :=
  (actualCovariantConeGradedEquiv (P:=P) f m).bijective

theorem actualCovariantHomConeChain_quasi : Quasi (actualCovariantHomConeChain (P:=P) f) :=
  DiagonalTriangle.bij_quasi (mappingCone (postLinear P f))
    (actualCovariantHomConeChain (P:=P) f) (actualCovariantHomConeChain_bijective (P:=P) f)

#print axioms actualCovariantHomConeChain_bijective
#print axioms actualCovariantHomConeChain_quasi
end HigherReconstruction.DiagonalEnriched
