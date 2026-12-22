import HigherReconstruction.HHBarCharActualCovariantConeFirstBoundaryComm
import HigherReconstruction.HHBarCharActualCovariantConeSecondBoundaryComm

/-! Assemble the two signed equations into a chain on the exact
covariant complexes, without requiring graded invertibility. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle

universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
variable {P M N : ModuleR Q} (f : Natural M N)

def actualCovariantHomConeChain :
    Chain (maps P (coneOf f)) (mappingCone (postLinear P f)) where
  app m := actualCovariantConeSplit f m
  comm m z := by
    let w := actualCovariantConeSplit f m z
    let C := mappingCone (postLinear P f)
    calc
      _ = C.d m (w.1,w.2) :=
        congrArg (C.d m) (show w = (w.1,w.2) from Prod.ext rfl rfl)
      _ = ((maps P N).d m w.1 + (postLinear P f).app (m+1) w.2,
          -((maps P M).d (m+1) w.2)) := actualCovariantPostCone_d f m w.1 w.2
      _ = _ := Prod.ext (actualCovariantConeSplit_first_comm f m z).symm
        (actualCovariantConeSplit_second_comm f m z).symm

#print axioms actualCovariantHomConeChain
end HigherReconstruction.DiagonalEnriched
