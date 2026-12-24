import HigherReconstruction.PaperJoins.Sec053TwoBoothSitesPrimitiveReadsFromOnePublishedKellerPanel
import HigherReconstruction.PaperJoins.Sec053OriginalMCMSummandFromActualBooth646Input
import HigherReconstruction.PaperJoins.Sec053TwoBoothSitesFullPathOfZigzag
import HigherReconstruction.PaperJoins.Sec053TwoOrderEquationsFromRead
import HigherReconstruction.NBRoot

/-! In the original geometric consequence, the two nonpositive
comparison maps are the actual maps at specified Booth sites. Their
MCM hypotheses and both primitive-chart presentations now come from
the named inputs at these same sites. The original full path is
consumed without another independently supplied point route. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison ContactFormal.HKR.CF.Laurent.Angle
open PolyComparison.Flow OneWidth PointRecovery.Morita PointRecovery.Morita.Hoch

variable {k R M I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [CommRing R] [Algebra k R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
variable {R' N J : Type} [Fintype J] [DecidableEq J]
    [CommRing R'] [Algebra k R'] [IsLocalRing R'] [IsNoetherianRing R'] [IsDomain R']
    [AddCommGroup N] [Module R' N] [Module.Finite R' N] [Module k N] [IsScalarTower k R' N]
    {K : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} k} {m : Morse k} {E : Equation k I R} {E' : Equation k J R'}
universe z
variable {kw : Type} [Field kw] [CharZero kw] {Zf : Type z} [Field Zf] [LinearOrder Zf]

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem originalRingsFromActualBooth646AndPublishedKeller53
    (A : Order k R M) (B : Order k R' N)
    (sa : BoothSite E M K m) (sb : BoothSite E' N K m)
    (pa : sa.Nonpositive 3) (pb : sb.Nonpositive 3)
    (z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)))
    (oa : Models.Classification E sa.sg sa.Γ)
    (ob : Models.Classification E' sb.sg sb.Γ)
    (Js : ∀ C : PointRecovery.Morita.Category.{0,0,0} k,
      PointRecovery.Morita.Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Jl : ∀ C : PointRecovery.Morita.Category.{0,0,1} k,
      PointRecovery.Morita.Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Ks : OrdinaryKellerGraphLaw31.{0,0,0} k)
    (Kl : OrdinaryKellerGraphLaw31.{0,0,1} k)
    (Ka : LiteralKellerOrdinaryAcrossRight31.{0,0,1} k)
    (Kd : LiteralKellerOrdinarySplitGeneration31.{0,0} k)
    (μ : Star.Analytic Zf kw) (D : ResidueDual.Node.Chart.Core (k':=kw) k)
    (ch : Moser.AffineZariski.ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (graph : Graph.COS41.{0,0} kw)
    (dr : (E.split m).normalized.o.isSome = true →
      DRComponentInput kw (E.split m).normalized.residual)
    (hA5 : Motion.Stokes.Configuration.A5 μ (E.orderA5 m) (E.paletteA5 m kw))
    (dr' : DR22 (E.paletteA5 m kw) (E.orderA5 m) (width (E.split m).normalized.residual)) :
    Nonempty (_root_.HigherReconstruction.Periodic.Cat.Path sa.sg sb.sg) ∧
    Nonempty (_root_.HigherReconstruction.Periodic.Cat.Path (_root_.HigherReconstruction.Periodic.Cat.closedWorld sa.sg (sa.Γ (R ⧸ maximalIdeal R)))
      (_root_.HigherReconstruction.Periodic.Cat.closedWorld sb.sg (sb.Γ (R' ⧸ maximalIdeal R')))) ∧
    Characteristic.K.HExt.Polar.Contact E.F E'.F ∧ Nonempty (R ≃ₐ[k] R') := by
  let roots := FiniteQuotient.Recognition.rootCondition nul
  obtain ⟨route⟩ := originalTwoBoothSitesFullPathOfZigzag53 A B sa sb
    (originalBooth646OnOriginalMCM53 A sa pa) (originalBooth646OnOriginalMCM53 B sb pb) z
  have res := originalTwoBoothSitesReadResiduesFromOnePublishedKeller53 A B sa sb oa ob
    Js Jl Ks Kl Ka Kd roots route
  exact ⟨⟨route⟩, res.1,
    originalTwoOrderEquationsFromRead53 A B μ D ch nul graph dr hA5 dr' roots res.2⟩

#print axioms originalRingsFromActualBooth646AndPublishedKeller53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
