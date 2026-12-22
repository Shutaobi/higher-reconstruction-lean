import HigherReconstruction.DiagonalPolarKeller
import HigherReconstruction.DiagonalGraphCut

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open PointRecovery.Morita PointRecovery.Morita.Hoch
open Axis.MatrixBar.FirstJet
namespace Split
universe u w w' ρ
variable {k : Type u} [Field k] [CharZero k]
    {I I' : Type u} {J : Type w} {J' : Type w'}
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    [Fintype J] [Fintype J'] (A : Split k I J) (B : Split k I' J')
set_option maxRecDepth 4500
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000

variable {O O' : Type (u+1)}
  {L : Periodic.Cat.{u} O} {L' : Periodic.Cat.{u} O'}
  [Periodic.Cat.Enriched k L] [Periodic.Cat.Enriched k L']
  (s : A.o.isSome = true ∨ B.o.isSome = true → ∃ a : k, a*a = -1)
  (Z : Periodic.Cat.DG k L) (Z' : Periodic.Cat.DG k L') (K : O) (K' : O')
  (sourceMF : Route A.normalized.chart.geometry (Z.full (L.thickOf K)).world.enhancement)
  (targetMF : Route B.normalized.chart.geometry (Z'.full (L'.thickOf K')).world.enhancement)
  (U : Chart.KellerData.{u,u,ρ} A.normalized.chart)
  (V : Chart.KellerData.{u,u,ρ} B.normalized.chart)


include s in
theorem recover_cut
    (p : Periodic.Cat.Path (Z.full (L.thickOf K)).world (Z'.full (L'.thickOf K')).world)
    (S : Trail ((sourceMF.trans p.route).trans targetMF.symm) U.ambient V.ambient) :
    A.normalized.Recovered B.normalized :=
  A.recover B s ((sourceMF.trans p.route).trans targetMF.symm) U V S

#print axioms recover_cut
#check recover_cut

end Split
end HigherReconstruction.Characteristic.K.HExt.Polar
end
