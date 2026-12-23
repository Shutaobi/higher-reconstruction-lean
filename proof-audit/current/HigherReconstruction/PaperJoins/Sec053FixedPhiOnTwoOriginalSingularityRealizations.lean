import HigherReconstruction.PaperJoins.Sec053OriginalFixedPhiToUnmarkedHypersurface
import HigherReconstruction.PaperJoins.Sec053OriginalCompletedQuotientToSameDsgSingleSide

/-! Fix the two given NCCRs and their own transfer, BCL and Booth presentations.
The two local singularity categories and their residue objects are the objects of
these very presentations, not independently chosen worlds and chosen paths.
No global IW criterion, cross-side functor or residue-preserving morphism. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [IsAdicComplete (maximalIdeal R) R] (A : Order k R M)
    [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
    [IsScalarTower A.S R M] [IsScalarTower k A.S M]


open HHBarMap HHBarMap.DGSide MinimalIngress Periodic

/-- This is the same original local input as inputsOfOriginalOnLengths53, with
the concrete third projectivity retained to construct the geometric generator.
The caller supplies no second transfer and no second periodic algebra. -/
def originalGeometricInputOnLengths53
    (h : OnLengths R k (Module.End R (R × M)) A.hull.E) (c : A.ComparisonsAt) :
    letI := A.active; OrdinaryNCCR ((C R M).data k) R := by
  letI := A.active
  exact {
    transfer := c.transfer, bcl := c.bcl, third := A.third
    E := A.hull.E, hull := A.hull.seed, iw := NCCR.IW.matlis A.third h
    L := c.L, booth := c.booth, period := c.period }

variable {R' N : Type} [CommRing R'] [Algebra k R'] [IsLocalRing R']
    [IsNoetherianRing R'] [IsDomain R'] [AddCommGroup N] [Module R' N]
    [Module.Finite R' N] [Module k N] [IsScalarTower k R' N]
    [IsAdicComplete (maximalIdeal R') R'] (B : Order k R' N)
    [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S R']
    [IsScalarTower B.S R' N] [IsScalarTower k B.S N]




open ResidueDual.Node.Chart
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison ContactFormal.HKR.CF.Laurent.Angle
open PolyComparison.Flow OneWidth
universe z
variable [CharZero k] {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (E : Equation k I R) (E' : Equation k J R') (morse : Morse k)
    {kw : Type} [Field kw] [CharZero kw] {Zf : Type z} [Field Zf] [LinearOrder Zf]

/- No free summand in M or N: these are original §5 hypotheses, used by the
single-side geometric realization, not extra NCCR or finite-length requirements. -/
section OriginalBasic
variable [IsEmpty (Corner R M)] [IsEmpty (Corner R' N)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
theorem paperFixedPhiOnTwoOriginalSingularityRealizations53
    (φ : Stable R M ≃ₐ[k] Stable R' N)
    (aAR : A.ARAt A.model) (aLD : A.stacksAt)
    (bAR : B.ARAt B.model) (bLD : B.stacksAt)
    (iwA : OnLengths R k (Module.End R (R × M)) A.hull.E)
    (iwB : OnLengths R' k (Module.End R' (R' × N)) B.hull.E)
    (roots : Block.RootCondition k)
    (FA : letI := A.active; Anchor.Local.Fibre (originalPeifferCoordinates51 ((C R M).data k)))
    (FB : letI := B.active; Anchor.Local.Fibre (originalPeifferCoordinates51 ((C R' N).data k)))
    (bclA : letI := A.active; NCCR.Restriction (presentation ((C R M).data k)) ((C R M).read k))
    (bclB : letI := B.active; NCCR.Restriction (presentation ((C R' N).data k)) ((C R' N).read k))
    (LA LB : AlgebraDG k)
    (boothA : Booth (full ((C R M).data k)) LA) (perA : PeriodUnit LA (-2))
    (boothB : Booth (full ((C R' N).data k)) LB) (perB : PeriodUnit LB (-2))
    (cos : letI := A.active
           ordinaryCOSForSameModel43 (originalPeifferMinimal51 ((C R M).data k) FA) FA.minimal.unary)
    (K : Cat.Perfect.{0,1} k) :
    letI := A.nonzero
    letI := A.active
    letI := B.nonzero
    letI := B.active
    let Aoriginal := originalGeometricInputOnLengths53 A iwA
      (literalOneSideComparisons53 A FA bclA LA boothA perA)
    let Boriginal := originalGeometricInputOnLengths53 B iwB
      (literalOneSideComparisons53 B FB bclB LB boothB perB)
    ∀ (X : Geometric K Aoriginal) (Y : Geometric K Boriginal)
    {ρ : Cat.Rep k R X.sg.O} {σ : Cat.Rep k R' Y.sg.O}
    {P : PointRecovery.Morita.Hoch.Panels.{0,0,1} k}
    (_x : Cat.SplitFrame P (E.split morse) X.sg (X.Γ (R ⧸ maximalIdeal R)))
    (_y : Cat.SplitFrame P (E'.split morse) Y.sg (Y.Γ (R' ⧸ maximalIdeal R')))
    (_g : ρ.Geometry X.sg.G (X.Γ (R ⧸ maximalIdeal R)))
    (_g' : σ.Geometry Y.sg.G (Y.Γ (R' ⧸ maximalIdeal R')))
    (μ : Star.Analytic Zf kw) (_D : ResidueDual.Node.Chart.Core (k':=kw) k)
    (_ch : Moser.AffineZariski.ChevalleyOpen k) (_nul : Moser.InverseLimit.AffineNullstellensatz k)
    (_graph : Graph.COS41.{0,0} kw)
    (_dr : (E.split morse).normalized.o.isSome = true →
      DRComponentInput kw (E.split morse).normalized.residual)
    (_hA5 : Motion.Stokes.Configuration.A5 μ (E.orderA5 morse) (E.paletteA5 morse kw))
    (_dr' : DR22 (E.paletteA5 morse kw) (E.orderA5 morse) (width (E.split morse).normalized.residual))
    (_hK : A.pack.chart.phiStar B.pack.chart φ 3 '' originalOrdinaryCentralK53 A aAR aLD FA =
        originalOrdinaryCentralK53 B bAR bLD FB),
    (∃ z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)),
      ∀ a, (actual (T:=R') (M:=N) k).symm (fullH0 ((C R' N).data k) (z.equiv 0 a)) =
        φ ((actual (T:=R) (M:=M) k).symm (fullH0 ((C R M).data k) a))) ∧
    Nonempty (Cat.Path X.sg Y.sg) ∧ Nonempty (Cat.Path
      (Cat.closedWorld X.sg (X.Γ (R ⧸ maximalIdeal R)))
      (Cat.closedWorld Y.sg (Y.Γ (R' ⧸ maximalIdeal R')))) ∧
    Characteristic.K.HExt.Polar.Contact E.F E'.F ∧ Nonempty (R ≃ₐ[k] R') := by
  letI := A.nonzero
  letI := A.active
  letI := B.nonzero
  letI := B.active
  dsimp only
  intro X Y ρ σ P x y g g' μ D ch nul graph dr hA5 dr' hK
  obtain ⟨s⟩ := X.originalCompletedQuotientToSameDsg53
  obtain ⟨t⟩ := Y.originalCompletedQuotientToSameDsg53
  exact paperOriginalFixedPhiToUnmarkedHypersurface53 A B E E' morse φ aAR aLD bAR bLD
    iwA iwB roots FA FB bclA bclB LA LB boothA perA boothB perB cos K s t x y g g'
    μ D ch nul graph dr hA5 dr' hK

#print axioms paperFixedPhiOnTwoOriginalSingularityRealizations53
end OriginalBasic
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end