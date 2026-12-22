import HigherReconstruction.DiagonalGraphRecognition
import HigherReconstruction.HHBarCharHExtPolarFinite
import HigherReconstruction.HHBarCharHExtPolarComparison

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open PointRecovery.Morita PointRecovery.Morita.Hoch
open Axis.MatrixBar.FirstJet
namespace Split
universe u v w w' ρ
variable {k : Type u} [Field k] [CharZero k]
    {I I' : Type v} {J : Type w} {J' : Type w'}
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    [Fintype J] [Fintype J'] (A : Split k I J) (B : Split k I' J')
set_option maxRecDepth 4500
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000


/-- The actual split equations, with no preselected maximal omitted
coordinates and no supplied primitive family, point comparison, or
central action. No compatibility with the even period is assumed. -/
theorem recover
    (s : A.o.isSome = true ∨ B.o.isSome = true → ∃ a : k, a*a = -1)
    (G : Route A.normalized.chart.geometry B.normalized.chart.geometry)
    (U : Chart.KellerData.{u,v,ρ} A.normalized.chart)
    (V : Chart.KellerData.{u,v,ρ} B.normalized.chart)
    (S : Trail G U.ambient V.ambient) :
    A.normalized.Recovered B.normalized :=
  A.normalized.from_points B.normalized (fun h => s (.inl h)) (fun h => s (.inr h))
    (A.normalized.chart.proposition25_keller B.normalized.chart A.normalized.blocks
      B.normalized.blocks A.normalized.normal B.normalized.normal G U V S)

#print axioms recover
#check recover

end Split
end HigherReconstruction.Characteristic.K.HExt.Polar
end
