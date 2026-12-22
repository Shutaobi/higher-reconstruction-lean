import HigherReconstruction.DiagonalPaintAtlas
import HigherReconstruction.DiagonalPolarKeller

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


/-- The route no longer carries additional Hochschild input: it
is the same actual unmarked dg route used throughout. -/
theorem recover_uniform
    (s : A.o.isSome = true ∨ B.o.isSome = true → ∃ a : k, a*a = -1)
    (H : Hoch.Uniform.{u,v} k)
    (G : Route A.normalized.chart.geometry B.normalized.chart.geometry) :
    A.normalized.Recovered B.normalized :=
  A.recover B s G (A.normalized.chart.rawOf H).keller
    (B.normalized.chart.rawOf H).keller (H.panels.large.trace G)

#print axioms recover_uniform
#check recover_uniform


end Split
end HigherReconstruction.Characteristic.K.HExt.Polar
end
