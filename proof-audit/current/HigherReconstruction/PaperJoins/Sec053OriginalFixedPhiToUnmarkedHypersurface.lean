import HigherReconstruction.JZA5
import HigherReconstruction.PeifferContactRead
import HigherReconstruction.PaperJoins.Sec053FixedPhiOriginalTernaries
import HigherReconstruction.PaperJoins.Sec053OriginalBoothPairToFullPath

/-! The unmarked geometric consequence of the two ORIGINAL ternary lines.
The marked dg zigzag is preserved as a witness; the resulting isomorphism of
base rings is only an existence result. We expose both one-sided geometric
realizations and the exact A.5/DR input, not an implication ReadPoint→Contact. -/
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
theorem paperOriginalFixedPhiToUnmarkedHypersurface53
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
    (K : Cat.Perfect.{0,1} k) {X Y : Cat.World.{0,1} k}
    (sigmaA : Cat.Path (K.model (full ((C R M).data k))).Z X)
    (sigmaB : Cat.Path (K.model (full ((C R' N).data k))).Z Y)
    {i : X.O} {j : Y.O} {ρ : Cat.Rep k R X.O} {σ : Cat.Rep k R' Y.O}
    {P : PointRecovery.Morita.Hoch.Panels.{0,0,1} k}
    (x : Cat.SplitFrame P (E.split morse) X i) (y : Cat.SplitFrame P (E'.split morse) Y j)
    (g : ρ.Geometry X.G i) (g' : σ.Geometry Y.G j)
    (μ : Star.Analytic Zf kw) (D : ResidueDual.Node.Chart.Core (k':=kw) k)
    (ch : Moser.AffineZariski.ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (graph : Graph.COS41.{0,0} kw)
    (dr : (E.split morse).normalized.o.isSome = true →
      DRComponentInput kw (E.split morse).normalized.residual)
    (hA5 : Motion.Stokes.Configuration.A5 μ (E.orderA5 morse) (E.paletteA5 morse kw))
    (dr' : DR22 (E.paletteA5 morse kw) (E.orderA5 morse) (width (E.split morse).normalized.residual))
    (hK : A.pack.chart.phiStar B.pack.chart φ 3 '' originalOrdinaryCentralK53 A aAR aLD FA =
        originalOrdinaryCentralK53 B bAR bLD FB) :
    (∃ z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)),
      ∀ a, (actual (T:=R') (M:=N) k).symm (fullH0 ((C R' N).data k) (z.equiv 0 a)) =
        φ ((actual (T:=R) (M:=M) k).symm (fullH0 ((C R M).data k) a))) ∧
    Nonempty (Cat.Path X Y) ∧ Nonempty (Cat.Path (Cat.closedWorld X i) (Cat.closedWorld Y j)) ∧
    Characteristic.K.HExt.Polar.Contact E.F E'.F ∧ Nonempty (R ≃ₐ[k] R') := by
  obtain ⟨z, hz⟩ := (paperFixedPhiOriginalTernaries53 A B φ aAR aLD bAR bLD iwA iwB roots
    FA FB bclA bclB LA LB boothA perA boothB perB cos).mpr hK
  obtain ⟨p⟩ := originalBoothPair_fullPath53 K z sigmaA sigmaB
  obtain ⟨pc, read⟩ := E.read_full E' morse x y g g' roots p
  have c := E.from_A5 E' morse μ D ch nul graph dr hA5 dr' read
  have fin := E.finish E' morse roots A.dim B.dim read c
  exact ⟨⟨z, hz⟩, ⟨p⟩, pc, fin.2.1, fin.2.2⟩

#print axioms paperOriginalFixedPhiToUnmarkedHypersurface53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
