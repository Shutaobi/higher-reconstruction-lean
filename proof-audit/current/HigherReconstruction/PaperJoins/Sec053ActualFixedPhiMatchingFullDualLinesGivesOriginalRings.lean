import HigherReconstruction.PaperJoins.Sec053PaperFixedPhiOnLiteralH0AndFullDualLines
import HigherReconstruction.PaperJoins.Sec053RingFromTwoActualBoothSitesGivenZigzag

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone CechSupport CechSupport.Lift.OriginalReductionPC
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [IsAdicComplete (maximalIdeal R) R] (A : Order k R M)
    [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
    [IsScalarTower A.S R M] [IsScalarTower k A.S M]


open HHBarMap HHBarMap.DGSide MinimalIngress Periodic

variable {R' N : Type} [CommRing R'] [Algebra k R'] [IsLocalRing R']
    [IsNoetherianRing R'] [IsDomain R'] [AddCommGroup N] [Module R' N]
    [Module.Finite R' N] [Module k N] [IsScalarTower k R' N]
    [IsAdicComplete (maximalIdeal R') R'] (B : Order k R' N)
    [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S R']
    [IsScalarTower B.S R' N] [IsScalarTower k B.S N]

open ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar

variable [CharZero k] {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {E : Equation k I R} {E' : Equation k J R'} {K : Cat.Perfect.{0,1} k} {m : Morse k}



open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison ContactFormal.HKR.CF.Laurent.Angle
open PolyComparison.Flow OneWidth
universe z
variable {kw : Type} [Field kw] [CharZero kw] {Zf : Type z} [Field Zf] [LinearOrder Zf]

private theorem markedExistenceConsequences53 {Z : Type*} {M : Z → Prop} {line geo : Prop}
    (classifier : (∃ z, M z) ↔ line) (geometric : Z → geo) :
    line → (∃ z, M z) ∧ geo := by
  intro matchLine
  obtain ⟨z, h⟩ := classifier.mpr matchLine
  exact ⟨⟨z, h⟩, geometric z⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 1800000 in
/-- A function proving the exact marked implication, with its proposition inferred from
the two actual formal theorems.  There is NO geometrical callback or independent
comparison in the public inputs. The specific mark pertains to the dg zigzag only. -/
def originalMatchedFullDualLinesGiveTheTwoRings53
    (phi : (C R M).A k ≃ₐ[k] (C R' N).A k)
    (aAR : A.ARAt A.model) (aLD : A.stacksAt)
    (bAR : B.ARAt B.model) (bLD : B.stacksAt)
    (iw : NCCR.IW.Criterion k)
    (roots : Block.RootCondition k)
    (lh : Anchor.Local.LHInput k) (bcl : NCCR.BCL.NativeBCL k)
    (sa : BoothSite E M K m) (sb : BoothSite E' N K m)
    (ha : ∀ i : ℤ, i ≤ 0 →
      Function.Bijective ((sa.src.f.thenMap (sa.arrow.endMap sa.Q)).onH i))
    (hb : ∀ i : ℤ, i ≤ 0 →
      Function.Bijective ((sb.src.f.thenMap (sb.arrow.endMap sb.Q)).onH i))
    (cos : letI := A.active
           let F := originalPeifferLHFibre51 ((C R M).data k) lh
           ordinaryCOSForSameModel43 (originalPeifferMinimal51 ((C R M).data k) F) F.minimal.unary)
    (FA : letI := A.active; Anchor.Local.Fibre (originalPeifferCoordinates51 ((C R M).data k)))
    (FB : letI := B.active; Anchor.Local.Fibre (originalPeifferCoordinates51 ((C R' N).data k)))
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
    (dr' : DR22 (E.paletteA5 m kw) (E.orderA5 m) (width (E.split m).normalized.residual)) :=
  markedExistenceConsequences53
    (paperFixedPhiOnLiteralH0AndFullDualLines53 A B phi aAR aLD bAR bLD
      iw roots lh bcl sa sb ha hb cos FA FB)
    (fun z => originalRingsOfTwoActualBoothSitesAndZigzag53 A B sa sb ha hb z
      oa ob cA cB μ D ch nul graph dr hA5 dr' roots)

#check @originalMatchedFullDualLinesGiveTheTwoRings53
#print axioms originalMatchedFullDualLinesGiveTheTwoRings53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
