import HigherReconstruction.PaperJoins.Sec085CanonicalRawWorldAllGradeReadAndConeConvention
import HigherReconstruction.PaperJoins.Sec085ChosenPhysicalGammaExactImageAndAutomaticStalkNaturality
import HigherReconstruction.PaperJoins.Sec085BoothLowerJointSYMarkedQuotientAndRegularFunctor

/- Construct the actual left half of the Booth lower data from the
canonical singular-Yoneda dg quotient of this ring itself. No old
World, object projection, embeddings, module markings, localized
functor, or auxiliary Orlov world is a premise. The two ordinary
triangle facts that remain refer to these exact specified arrows. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open PointRecovery.Morita Periodic
open Characteristic.K.HExt.Polar BRTV BRTV.Fibre SYStalk.OmegaCup31
set_option autoImplicit false
set_option maxRecDepth 13500
set_option maxHeartbeats 2500000
variable (k R : Type) [Field k] [CommRing R] [Algebra k R]

abbrev actualOriginalSYChosenWorld85 : Cat.World.{0,1} k :=
  actualNativeTableOldWorld85 (actualSYReferenceSingularity31 k (R:=R)).model.dg

abbrev actualOriginalSYChosenRead85 :
    (actualOriginalSYChosenWorld85 k R).enhancement.dg.Embedding
      (actualSYReferenceSingularity31 k (R:=R)).model.dg :=
  actualNativeTableOldWorldReadEmbedding85 (actualSYReferenceSingularity31 k (R:=R)).model.dg

def actualOriginalSYStalkGamma85 (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N] :
    (actualOriginalSYChosenWorld85 k R).O :=
  (actualSYReferenceSingularity31 k (R:=R)).coh.atModule (show BRTV.Coh R from { M := N })

def actualOriginalSYStalkReflexiveMark85 (N : BRTV.Coh R) :
    (actualSYReferenceSingularity31 k (R:=R)).model.dg.Match
      ((actualOriginalSYChosenRead85 k R).obj (actualOriginalSYStalkGamma85 k R N.M))
      ((actualSYReferenceSingularity31 k (R:=R)).coh.atModule N) :=
  Table.Match.refl (actualSYReferenceSingularity31 k (R:=R)).model.dg
    ((actualSYReferenceSingularity31 k (R:=R)).coh.atModule N)

abbrev ActualOriginalSYStalkSES85 : Prop :=
  ActualChosenStalkShortExactTriangles85 (actualOriginalSYChosenWorld85 k R)
    (actualOriginalSYStalkGamma85 k R) (actualOriginalSYChosenRead85 k R)
    (actualOriginalSYStalkReflexiveMark85 k R)

variable [IsLocalRing R]
variable (ses : ActualOriginalSYStalkSES85 k R) (fill : (actualOriginalSYChosenWorld85 k R).G.Fill)

def actualOriginalSYFromNativeStalksAndTR385 : ActualFiniteModuleSYRealization85 k R where
  Y := actualOriginalSYChosenWorld85 k R
  Γ := actualOriginalSYStalkGamma85 k R
  image := actualChosenOldWorldExactImage85 (actualOriginalSYChosenWorld85 k R)
    (actualOriginalSYStalkGamma85 k R) (actualOriginalSYChosenRead85 k R)
    (actualOriginalSYStalkReflexiveMark85 k R) ses
  inc := actualOriginalSYChosenRead85 k R
  agree N := ⟨actualOriginalSYStalkReflexiveMark85 k R N⟩
  cones := actualNativeOldWorldConeConvention85 (actualSYReferenceSingularity31 k (R:=R)).model.dg
  fill := fill

def actualOriginalSYProjectedModulesAreNatural85 :
    let Q := actualOriginalSYFromNativeStalksAndTR385 k R ses fill
    ActualGammaStalkNaturalSelection85 Q.Y Q.Γ Q.image Q.inc :=
  actualGammaSelectionFromCanonicalExactImage85 (actualOriginalSYChosenWorld85 k R)
    (actualOriginalSYStalkGamma85 k R) (actualOriginalSYChosenRead85 k R)
    (actualOriginalSYStalkReflexiveMark85 k R) ses

#print axioms actualOriginalSYFromNativeStalksAndTR385
#print axioms actualOriginalSYProjectedModulesAreNatural85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end