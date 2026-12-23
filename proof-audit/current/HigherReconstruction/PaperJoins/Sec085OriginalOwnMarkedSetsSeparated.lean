import HigherReconstruction.PaperJoins.Sec085OriginalAllMarkingsOnTwoHcGeometries
import HigherReconstruction.PaperJoins.Sec085OriginalOneSideLineOwnNormalizedTernary

/-! Orbit separation is now expressed in the actual two chosen ordinary
minimal ternaries. No equality of their signed cocycles or of their fields
with the particular transfer in the fixed geometric certificate is needed. -/
noncomputable section
set_option autoImplicit false
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk.MarkedData
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.Periodic HigherReconstruction.FiniteQuotient
open HigherReconstruction.PeifferBar HigherReconstruction.PeifferBar.Adjoined
open HigherReconstruction.PeifferBar.Adjoined.Modifying
open HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
open HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
open PeifferLinear PeifferBridge TwoTerm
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
open HigherReconstruction.FiniteQuotient
open HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.HExt.Polar
open HigherReconstruction.Characteristic.K.HExt HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open PolyComparison.Flow
universe z

variable {K : Type} [Field K] [CharZero K] {c d : K}
  [Fact (Height.Serre (Formal.S K))]
  {T : MarkedData c} {S : MarkedData d} {base : Block.RootCondition K}
  (a : T.Side base) (b : S.Side base)

namespace Side
/-- A concrete subset in the common ordinary HH³ for an independently transferred
minimal fibre on the original geometric side. It does not name or choose a cocycle
identification across the two sides. -/
def originalOwnMarkedSet85 {R : Type} [Ring R] [Algebra K R]
    (D : Pack K R) (α : T.Ordinary ≃ₐ[K] R)
    (F : Anchor.Local.Fibre (originalPeifferCoordinates51 T.W)) :
    Set (FixedPhi.Ordinary.HH D.chart.actions 3) :=
  (T.markedPack base).chart.phiStar D.chart α 3 ''
    (T.markedPack base).chart.canonicalCyclic
      (originalLHActualTernaryCycle53 T.W F (a.coefficient T.sectionChoice).coefficients)

omit [Fact (Height.Serre (Formal.S K))] in
theorem line_as_originalOwnMarkedSet85 {R : Type} [Ring R] [Algebra K R]
    (D : Pack K R) (α : T.Ordinary ≃ₐ[K] R)
    (F : Anchor.Local.Fibre (originalPeifferCoordinates51 T.W)) :
    (a.line D α : Set (FixedPhi.Ordinary.HH D.chart.actions 3)) =
      a.originalOwnMarkedSet85 D α F :=
  a.line_eq_own_normalized_ternary85 D α F

omit [Fact (Height.Serre (Formal.S K))] in
theorem originalOwnMarkedSetsSeparated85 {R : Type} [Ring R] [Algebra K R]
    (D : Pack K R) (α : T.Ordinary ≃ₐ[K] R) (δ : S.Ordinary ≃ₐ[K] R)
    (FA : Anchor.Local.Fibre (originalPeifferCoordinates51 T.W))
    (FB : Anchor.Local.Fibre (originalPeifferCoordinates51 S.W))
    (dis : ∀ β : R ≃ₐ[K] R, First.move D β (a.line D α) ≠ b.line D δ) :
    ∀ β : R ≃ₐ[K] R, D.chart.phiStar D.chart β 3 '' a.originalOwnMarkedSet85 D α FA ≠
      b.originalOwnMarkedSet85 D δ FB := by
  intro β h
  apply dis β
  apply SetLike.coe_injective
  rw [First.move_carrier, a.line_as_originalOwnMarkedSet85 D α FA,
    b.line_as_originalOwnMarkedSet85 D δ FB]
  exact h

#print axioms line_as_originalOwnMarkedSet85
#print axioms originalOwnMarkedSetsSeparated85
end Side
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk.MarkedData
end
