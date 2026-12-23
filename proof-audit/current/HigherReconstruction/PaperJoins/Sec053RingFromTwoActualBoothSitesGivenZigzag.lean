import HigherReconstruction.PaperJoins.Sec053TwoBoothSitesFullPathOfZigzag
import HigherReconstruction.PaperJoins.Sec053TwoBoothSitesReadResidues
import HigherReconstruction.PaperJoins.Sec053TwoOrderEquationsFromRead

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone CechSupport
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

open HHBarMap HHBarMap.DGSide MinimalIngress Periodic
open ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar
variable {k R M I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [CommRing R] [Algebra k R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
variable {R' N J : Type} [Fintype J] [DecidableEq J]
    [CommRing R'] [Algebra k R'] [IsLocalRing R'] [IsNoetherianRing R'] [IsDomain R']
    [AddCommGroup N] [Module R' N] [Module.Finite R' N] [Module k N] [IsScalarTower k R' N]
    {K : Cat.Perfect.{0,1} k} {m : Morse k} {E : Equation k I R} {E' : Equation k J R'}
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison ContactFormal.HKR.CF.Laurent.Angle
open PolyComparison.Flow OneWidth
universe z
variable {kw : Type} [Field kw] [CharZero kw] {Zf : Type z} [Field Zf] [LinearOrder Zf]


set_option maxRecDepth 9000 in
set_option maxHeartbeats 1000000 in
/-- Common geometric consequence used by both branches of the contraction result:
one zigzag of the two original full algebras suffices. There is no chosen
ordinary marking here: a fixed-mark lift is stronger and supplied separately. -/
theorem originalRingsOfTwoActualBoothSitesAndZigzag53
    (A : Order k R M) (B : Order k R' N)
    (sa : BoothSite E M K m) (sb : BoothSite E' N K m)
    (ha : ∀ i : ℤ, i ≤ 0 →
      Function.Bijective ((sa.src.f.thenMap (sa.arrow.endMap sa.Q)).onH i))
    (hb : ∀ i : ℤ, i ≤ 0 →
      Function.Bijective ((sb.src.f.thenMap (sb.arrow.endMap sb.Q)).onH i))
    (z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)))
    (oa : Models.Classification E sa.sg sa.Γ)
    (ob : Models.Classification E' sb.sg sb.Γ)
    {P : PointRecovery.Morita.Hoch.Panels.{0,0,1} k}
    (cA : (E.split m).normalized.chart.Presentation P)
    (cB : (E'.split m).normalized.chart.Presentation P)
    (μ : Star.Analytic Zf kw) (D : ResidueDual.Node.Chart.Core (k':=kw) k)
    (ch : Moser.AffineZariski.ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (graph : Graph.COS41.{0,0} kw)
    (dr : (E.split m).normalized.o.isSome = true →
      DRComponentInput kw (E.split m).normalized.residual)
    (hA5 : Motion.Stokes.Configuration.A5 μ (E.orderA5 m) (E.paletteA5 m kw))
    (dr' : DR22 (E.paletteA5 m kw) (E.orderA5 m) (width (E.split m).normalized.residual))
    (roots : Block.RootCondition k) :
    Nonempty (Cat.Path sa.sg sb.sg) ∧
    Nonempty (Cat.Path (Cat.closedWorld sa.sg (sa.Γ (R ⧸ maximalIdeal R)))
      (Cat.closedWorld sb.sg (sb.Γ (R' ⧸ maximalIdeal R')))) ∧
    Characteristic.K.HExt.Polar.Contact E.F E'.F ∧ Nonempty (R ≃ₐ[k] R') := by
  obtain ⟨route⟩ := originalTwoBoothSitesFullPathOfZigzag53 A B sa sb ha hb z
  have res := originalTwoBoothSitesReadResidues53 A B sa sb oa ob cA cB roots route
  exact ⟨⟨route⟩, res.1, originalTwoOrderEquationsFromRead53 A B μ D ch nul graph dr hA5 dr' roots res.2⟩

#print axioms originalRingsOfTwoActualBoothSitesAndZigzag53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
