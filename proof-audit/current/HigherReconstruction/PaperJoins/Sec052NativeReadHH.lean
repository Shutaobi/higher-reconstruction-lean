import HigherReconstruction.PaperJoins.Sec053OrdinaryHHFullDualActions

noncomputable section
namespace HigherReconstruction.FixedPhi.Ordinary
open HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Lift.OriginalReductionPC.FullDualHH
universe u
variable {k C A X V : Type u} [Field k] [CommRing C] [Ring A] [Algebra k A]
  [AddCommGroup X] [AddCommGroup V] [Module k X] [Module k V] [Module C X]
  [SMulCommClass C k X]

/-- Elaborate the actual coefficient-change ordinary HH map ONCE on
abstract carriers; the native specialization introduces no new action. -/
def exactNativeReadHH52 (a : FixedPhi.Actions k C A X) (j : X ≃ₗ[k] V) (n : ℤ) :=
  letI := centreRead53 C j
  letI := centreComm53 C j
  transportEquiv (changeRead53 a j) n
#print axioms exactNativeReadHH52
end HigherReconstruction.FixedPhi.Ordinary
end
