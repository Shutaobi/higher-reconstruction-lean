import HigherReconstruction.PaperJoins.Sec085CanonicalOldGammaStalkSESOnExactNativeMaps
import HigherReconstruction.PaperJoins.Sec085ActualOriginalRepresentedTestTR3Fill

/- The left half on the actual input ring: no chosen old World, no
independent stalk mark or naturality, no triangle axiom, and no
short-exact-sequence axiom. Every one of these comes from its own
Singular Yoneda quotient. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open PointRecovery.Morita HigherReconstruction.Characteristic.K.HExt.Polar
open BRTV BRTV.Fibre SYStalk.OmegaCup31
set_option autoImplicit false
set_option maxRecDepth 7500
variable (k R : Type) [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]

def actualOriginalSYChosenFiniteModuleQuotient85 : ActualFiniteModuleSYRealization85 k R :=
  actualOriginalSYFromNativeStalksAndTR385 k R (actualOriginalSYChosenStalkSESLaw85 k R)
    (actualNativeTestPeriodicFill85 (actualSYReferenceSingularity31 k (R:=R)).model.dg)

def actualOriginalSYChosenFiniteModuleNaturality85 :
    let Q := actualOriginalSYChosenFiniteModuleQuotient85 k R
    ActualGammaStalkNaturalSelection85 Q.Y Q.Γ Q.image Q.inc :=
  actualOriginalSYProjectedModulesAreNatural85 k R (actualOriginalSYChosenStalkSESLaw85 k R)
    (actualNativeTestPeriodicFill85 (actualSYReferenceSingularity31 k (R:=R)).model.dg)

#print axioms actualOriginalSYChosenFiniteModuleQuotient85
#print axioms actualOriginalSYChosenFiniteModuleNaturality85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end