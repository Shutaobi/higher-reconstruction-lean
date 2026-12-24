import HigherReconstruction.PaperJoins.Sec078OriginalBoothWorldCanonicalWholeRoute

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone CechSupport
open HHBarMap HHBarMap.DGSide MinimalIngress Periodic
open ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open BRTV BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open SYStalk.OmegaCup31 Hyperbolic
open DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Hoch
open Axis.MatrixBar.FirstJet
open BRTV.Source.Raw
open Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes Motion.Stokes.Configuration
open ResidueDual.Node.Chart.OneWidth

variable {k R M I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [CommRing R] [Algebra k R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
variable {R' N J : Type} [Fintype J] [DecidableEq J]
    [CommRing R'] [Algebra k R'] [IsLocalRing R'] [IsNoetherianRing R'] [IsDomain R']
    [AddCommGroup N] [Module R' N] [Module.Finite R' N] [Module k N] [IsScalarTower k R' N]
    {K : Cat.Perfect.{0,1} k} {m : Morse k} {E : Equation k I R} {E' : Equation k J R'}
variable {h : Type} [Field h] [CharZero h]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The shared endpoint for finite and nonfinite 7.8. From the one actual
zigzag, take the two original Booth sites to the actual canonical SY models,
then use the proven printed four conditions. In particular this does not
receive Models.Classification or normalized.chart.Presentation of the old
arbitrary worlds. The one-sided literature and published real Eq.(7) remain
visible as in the proven Theorem 2.1. -/
theorem originalRingsOfTwoActualBoothSitesViaCanonicalFour78
    (A : Order k R M) (B : Order k R' N)
    (sa : BoothSite E M K m) (sb : BoothSite E' N K m)
    (ha : ∀ i : ℤ, i ≤ 0 →
      Function.Bijective ((sa.src.f.thenMap (sa.arrow.endMap sa.Q)).onH i))
    (hb : ∀ i : ℤ, i ≤ 0 →
      Function.Bijective ((sb.src.f.thenMap (sb.arrow.endMap sb.Q)).onH i))
    (z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)))
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hCW : CW93PublishedFiniteStatement31 k R) (hCW' : CW93PublishedFiniteStatement31 k R')
    (hStacks : NativeDepthSingletonExtendStacks090R31 (P k I))
    (hStacks' : NativeDepthSingletonExtendStacks090R31 (P k J))
    (Js : ∀ C : PointRecovery.Morita.Category.{0,0,0} k,
      Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Jl : ∀ C : PointRecovery.Morita.Category.{0,0,1} k,
      Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Ks : OrdinaryKellerGraphLaw31.{0,0,0} k) (Kl : OrdinaryKellerGraphLaw31.{0,0,1} k)
    (Kperfect : KellerActualRepGeneratesOrdinaryRestriction25.{0,0} k)
    (scalar : ℝ →+* h)
    (h7 : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31
      (E.orderA5 m))
    (D : ResidueDual.Node.Chart.Core (k':=h) k)
    (ch : Moser.AffineZariski.ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (cos : Graph.COS41.{0,0} h)
    (dr : (E.split m).o.isSome = true → DRComponentInput h (E.split m).residual)
    (dr' : DR22 ((E.split m).normalized.ordered h) (fixedLabels (E.split m).residual)
      (width (E.split m).residual))
    (period : Hyperbolic.Periodicity k)
    (takE : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R) (Fintype.card I - 1))
    (takF : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R') (Fintype.card J - 1)) :
    Nonempty (OnPerfect (actualSYReferenceSingularity31 k (R:=R)).model
      (actualSYReferenceSingularity31 k (R:=R')).model) ∧
    Characteristic.K.HExt.Polar.Contact E.F E'.F ∧ Nonempty (R ≃ₐ[k] R') := by
  obtain ⟨route⟩ := originalTwoBoothSitesFullPathOfZigzag53 A B sa sb ha hb z
  let q := Models.originalBoothFullPathToCanonicalWhole78 sa.original sb.original route
    hNamed hCW hCW' hStacks hStacks'
  have hq : Nonempty (OnPerfect (actualSYReferenceSingularity31 k (R:=R)).model
        (actualSYReferenceSingularity31 k (R:=R')).model) := ⟨q⟩
  have all := originalFourConditionsFromKellerPerfectAndSameSizeLaw21
      E E' m hNamed hCW hCW' hStacks hStacks' Js Jl Ks Kl Kperfect
      scalar h7 D ch nul cos dr dr' period takE takF
  have supp := all.2.2.2.1.mp hq
  have rings := all.2.2.2.2.2.1 supp 3
    (PrimeGrowth.Hypersurface.three_chains.mpr A.dim)
    (PrimeGrowth.Hypersurface.three_chains.mpr B.dim)
  exact ⟨hq, rings.2.1, rings.2.2⟩

#print axioms originalRingsOfTwoActualBoothSitesViaCanonicalFour78
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
