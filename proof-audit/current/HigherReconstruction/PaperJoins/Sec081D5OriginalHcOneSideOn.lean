import HigherReconstruction.PaperJoins.Sec081D5OriginalHcDivideTailsMarkedVacuum
import HigherReconstruction.PaperJoins.Sec081D5OriginalModelResidueFromOneMarkedVacuum
import HigherReconstruction.PaperJoins.Sec081D5OriginalNormalizedPanelAndCMOrder

-- Append after the installed joint residue and split module declarations;
-- also import HigherReconstruction.PaperJoins.Sec081D5OriginalNormalizedPanelAndCMOrder
-- at the file header. These two forward dependencies were not assigned formal names yet.
noncomputable section
set_option autoImplicit false
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk.MarkedData
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.Periodic HigherReconstruction.FiniteQuotient
open HigherReconstruction.PeifferBar HigherReconstruction.PeifferBar.Adjoined
open HigherReconstruction.PeifferBar.Adjoined.Modifying
open HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
open GenericDoubleRoot Singular Transfer Transfer.GeometryMap Transfer.GeometryMap.Reduction
open Ordered Odd ResidueDual ResidueDual.Series ResidueDual.Node.Chart

attribute [local instance] Ordered.scalars tower
attribute [local instance] Transfer.disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.scalars local_ring
  HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth
attribute [local instance] addM baseM vecM scalars ambient compatible finiteM nonzeroM no_free
attribute [local instance] MarkedData.addA MarkedData.modA MarkedData.ring MarkedData.alg
attribute [local instance] complete Adjoined.neActual Corner.finite Series.isLocal Series.isNoetherian
attribute [local instance] First.four isDomain
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 240000
variable {K : Type} [Field K] [CharZero K] {c : K}
  [Fact (Height.Serre (Formal.S K))]
  {T : MarkedData c} {base : Block.RootCondition K} (a : T.Side base)
  {B : Cat.Perfect.{0,1} K} (G : Geometric B a.nccr)
  (p : Models (First.germ c) G.sg G.Γ)


/-- A single physical side a. No ordinary-algebra marking, comparison of
unrelated rings, or cross-fibre equivalence appears in the construction. -/
def originalHcOneSideOn22
    {P : PointRecovery.Morita.Hoch.Panels.{0,0,1} K}
    (m : Morse K) (n : p.Normalization m)
    (panels : ((First.germ c).split m).normalized.chart.Presentation P)
    (buch : Tak.Buchweitz G.sg G.Γ) (fill : G.sg.G.Fill) (tak : Tak.Theorem66 buch.C)
    (pv : HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Koszul
      (HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ofEquiv
        (First.germ c).coords) p.singular) : On a m B P where
  geometry := G
  r := p.rep
  g := ⟨p.stable G.image, originalHcChosenCokernelsOrder22 a G p buch fill tak,
    p.originalKappaResidueFromOneVacuum22 G.image (First.originalHcDivideTailsSplit22 c)
      (First.originalHcVacuumAtDivideTails22 c p.singular pv)⟩
  split := originalHcNormalizedPanelFrame22 a G p m n panels

#print axioms originalHcOneSideOn22
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk.MarkedData
end
