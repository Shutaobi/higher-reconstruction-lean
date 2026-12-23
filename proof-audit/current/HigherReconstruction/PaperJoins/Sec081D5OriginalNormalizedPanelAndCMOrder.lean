import HigherReconstruction.D5GeoOrbitFrame
import HigherReconstruction.NQModule

/-! Two actual fields of the one-sided D5 marked-point comparison.  No
cross-fibre isomorphism, replacement of Γ(k), or support classification
on an arbitrary chosen category is supplied as a premise. -/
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

/-- The comparison of the normalized presentation lands at the closed
world of this very Γ(k), by the unchanged original inclusion. -/
def originalHcNormalizedPanelFrame22
    {P : PointRecovery.Morita.Hoch.Panels.{0,0,1} K}
    (m : Morse K) (n : p.Normalization m)
    (panels : ((First.germ c).split m).normalized.chart.Presentation P) :
    Cat.SplitFrame P ((First.germ c).split m) G.sg
      (G.Γ (Local.BaseRing c ⧸ IsLocalRing.maximalIdeal (Local.BaseRing c))) where
  mf := ((p.normalized m n).supported ((First.germ c).split_nz m)).some
  frame := panels

/-- The CM classification is invoked in its proper category and transported
along the actual same module functor. The three terms are the original
Cartan-time and section coordinates in the completed threefold, not a
depth claim for a chosen stable model. -/
theorem originalHcChosenCokernelsOrder22 (b : Tak.Buchweitz G.sg G.Γ)
    (fill : G.sg.G.Fill) (t : Tak.Theorem66 b.C) : p.rep.Takahashi G.sg.G := by
  have d : Depth.AtLeast (Local.BaseRing c) (Local.BaseRing c) 3 :=
    ⟨[Local.time c, Local.dz c, Local.dy c], rfl, Local.in_maximal c,
     Depth.Trace.regular_of_weak (Local.in_maximal c) (Local.depth_three c)⟩
  exact p.assigned_order (Models.order_of_cm (First.germ c) G.sg G.Γ d
    (b.classification p d fill t))

#print axioms originalHcNormalizedPanelFrame22
#print axioms originalHcChosenCokernelsOrder22
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk.MarkedData
end
