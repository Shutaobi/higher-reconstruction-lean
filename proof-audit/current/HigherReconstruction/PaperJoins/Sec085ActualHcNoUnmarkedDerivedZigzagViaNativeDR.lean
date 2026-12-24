import HigherReconstruction.PaperJoins.Sec053OriginalMCMSummandFromActualBooth646Input
import HigherReconstruction.PaperJoins.Sec053TwoBoothSitesFullPathOfZigzag
import HigherReconstruction.PaperJoins.Sec078OriginalTwoBoothModelsToTrueSYCanonicalFour
import HigherReconstruction.PaperJoins.Sec021OriginalFourConditionsWithNativeDRPiZero
import HigherReconstruction.PaperJoins.Sec085ActualUnmarkedOriginalFamilyFibreAnd22JetDistinguishParameter

/-! The original no-full-zigzag assertion used in Corollary 8.5,
through the two actual Booth columns and the native DR four
conditions. There is no fixed-φ, finite contraction-algebra, or
Brown–Wemyss hypothesis. A putative unmarked full path itself gives
the original canonical supported equivalence and equal-dimensional
ring isomorphism, contradicted by the actual H_c twenty-two jets. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
section
variable (k R M : Type) [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
-- Elaborate the literal original quotient before specializing R to the
-- completed H_c coordinate ring. This is an abbreviation of the same DGA.
private abbrev actualHcOriginalFullEndpoint85 := full ((C R M).data k)
end
open ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison ContactFormal.HKR.CF.Laurent.Angle
open PolyComparison.Flow OneWidth PointRecovery.Morita PointRecovery.Morita.Hoch
open BRTV BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open SYStalk.OmegaCup31 Hyperbolic DiagonalDGA Axis.MatrixBar.FirstJet
open BRTV.Source.Raw
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex

variable {k : Type} [Field k] [CharZero k] {c d : k}
variable {M I : Type} [Fintype I] [DecidableEq I]
  [IsLocalRing (Local.BaseRing c)] [IsNoetherianRing (Local.BaseRing c)] [IsDomain (Local.BaseRing c)]
  [AddCommGroup M] [Module (Local.BaseRing c) M] [Module.Finite (Local.BaseRing c) M] [Module k M]
  [IsScalarTower k (Local.BaseRing c) M]
variable {N J : Type} [Fintype J] [DecidableEq J]
  [IsLocalRing (Local.BaseRing d)] [IsNoetherianRing (Local.BaseRing d)] [IsDomain (Local.BaseRing d)]
  [AddCommGroup N] [Module (Local.BaseRing d) N] [Module.Finite (Local.BaseRing d) N] [Module k N]
  [IsScalarTower k (Local.BaseRing d) N]
variable {K : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} k} {m : Morse k}
  {E : Equation k I (Local.BaseRing c)} {E' : Equation k J (Local.BaseRing d)}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem originalHcNoUnmarkedDerivedZigzagViaNativeDR85
    (A : Order k (Local.BaseRing c) M) (B : Order k (Local.BaseRing d) N)
    (sa : BoothSite E M K m) (sb : BoothSite E' N K m)
    (pa : sa.Nonpositive 3) (pb : sb.Nonpositive 3)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hCW : CW93PublishedFiniteStatement31 k (Local.BaseRing c))
    (hCW' : CW93PublishedFiniteStatement31 k (Local.BaseRing d))
    (hStacks : NativeDepthSingletonExtendStacks090R31 (P k I))
    (hStacks' : NativeDepthSingletonExtendStacks090R31 (P k J))
    (Js : ∀ C : PointRecovery.Morita.Category.{0,0,0} k,
      PointRecovery.Morita.Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Jl : ∀ C : PointRecovery.Morita.Category.{0,0,1} k,
      PointRecovery.Morita.Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Ks : OrdinaryKellerGraphLaw31.{0,0,0} k)
    (Kl : OrdinaryKellerGraphLaw31.{0,0,1} k)
    (Kperfect : KellerActualRepGeneratesOrdinaryRestriction25.{0,0} k)
    (h7 : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31
      (E.orderA5 m))
    (ch : Moser.AffineZariski.ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (ex : Kadeishvili.{0,0} k) (crossing : Crossing.{0,0} k)
    (period : Hyperbolic.Periodicity k)
    (takE : ActualCohOrdinarySupportInverseTakahashi51021 (R:=Local.BaseRing c) (Fintype.card I - 1))
    (takF : ActualCohOrdinarySupportInverseTakahashi51021 (R:=Local.BaseRing d) (Fintype.card J - 1))
    (ne : c ≠ d) :
    let CF := Classical.choice (cfCommonCoefficientField_exists31 k ℝ)
    letI : CharZero CF.L := cfCommonCoefficientField_charZero31 CF
    ∀ (_unique : Uniqueness.{0,0} CF.L) (_graph : Graph.COS41.{0,0} CF.L)
      (_nativeDR : ActualNativeDRPiZeroInput31 CF.L (E.split m).residual),
      IsEmpty (Zigzag (actualHcOriginalFullEndpoint85 k (Local.BaseRing c) M)
        (actualHcOriginalFullEndpoint85 k (Local.BaseRing d) N)) := by
  intro CF unique graph nativeDR
  letI : CharZero CF.L := cfCommonCoefficientField_charZero31 CF
  refine ⟨fun z => ?_⟩
  obtain ⟨route⟩ := originalTwoBoothSitesFullPathOfZigzag53 A B sa sb
    (originalBooth646OnOriginalMCM53 A sa pa) (originalBooth646OnOriginalMCM53 B sb pb) z
  let q := OneCurve.Four.Models.originalBoothFullPathToCanonicalWhole78 sa.original sb.original route
    hNamed hCW hCW' hStacks hStacks'
  have hq : Nonempty (OnPerfect (actualSYReferenceSingularity31 k (R:=Local.BaseRing c)).model
    (actualSYReferenceSingularity31 k (R:=Local.BaseRing d)).model) := ⟨q⟩
  have all := originalFourConditionsViaActualNativeDRPiZero21
    E E' m hNamed hCW hCW' hStacks hStacks' Js Jl Ks Kl Kperfect h7 ch nul
    ex crossing period takE takF (@unique) (@graph) nativeDR
  have supp := all.2.2.2.1.mp hq
  have rings := all.2.2.2.2.2.1 supp 3
    (PrimeGrowth.Hypersurface.three_chains.mpr A.dim)
    (PrimeGrowth.Hypersurface.three_chains.mpr B.dim)
  exact ne (Jets22.completed_iff.mp rings.2.2)

#print axioms originalHcNoUnmarkedDerivedZigzagViaNativeDR85
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
