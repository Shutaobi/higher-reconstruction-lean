import HigherReconstruction.PaperJoins.Sec031GivenSupportedPerfPhysicalProfileFixedAmbient
import HigherReconstruction.DiagonalWalkActualStandardFromPublished31
import HigherReconstruction.DiagonalSelectedTwOriginal
import HigherReconstruction.NBRoot
import HigherReconstruction.DiagonalSection31PublishedRealCFEquation731

/-! The actual physical real integral, not a chart selected from arbitrary
mass data and not a chosen cofree morphism. The single named external
CF Appendix A.8 equation is on the published weighted graph sum itself.
Only the auxiliary field h receives ℝ; no scalar map k→h or ℝ→k is chosen.
The original supported route p and its marked recovery are unchanged. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian DiagonalMixed DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Hoch
open Axis.MatrixBar.FirstJet BoundedCoh SYStalk.OmegaCup31
open Characteristic.K Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes Motion.Stokes.Configuration
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open ResidueDual.Node.Chart (Equation Morse fixedLabels)
open ResidueDual.Node.Chart.OneWidth

variable {k h I J R R' : Type} [Field k] [CharZero k]
  [Field h] [CharZero h]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing R] [CommRing R'] [_root_.Algebra k R] [_root_.Algebra k R']
  [IsLocalRing R] [IsLocalRing R']

theorem originalSupportedPerfToProfileViaPublishedRealCF21
    (E : Equation k I R) (F : Equation k J R') (M : Morse k)
    (p : OnPerfect (actualSYReferenceSingularity31 k (R:=R)).supported
      (actualSYReferenceSingularity31 k (R:=R')).supported)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hCW : CW93PublishedFiniteStatement31 k R) (hCW' : CW93PublishedFiniteStatement31 k R')
    (hStacks : Fibre.NativeDepthSingletonExtendStacks090R31 (P k I))
    (hStacks' : Fibre.NativeDepthSingletonExtendStacks090R31 (P k J))
    (Js : ∀ C : PointRecovery.Morita.Category.{0,0,0} k,
      Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Jl : ∀ C : PointRecovery.Morita.Category.{0,0,1} k,
      Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Ks : OrdinaryKellerGraphLaw31.{0,0,0} k) (Kl : OrdinaryKellerGraphLaw31.{0,0,1} k)
    (Ka : LiteralKellerOrdinaryAcrossRight31.{0,0,1} k)
    (Kd : LiteralKellerOrdinarySplitGeneration31.{0,0} k)
    (scalar : ℝ →+* h)
    (h7 : Intrinsic.PublishedRealCFEquation7_31 (E.orderA5 M))
    (D : ResidueDual.Node.Chart.Core (k':=h) k)
    (ch : Moser.AffineZariski.ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (cos : Graph.COS41.{0,0} h)
    (dr : (E.split M).o.isSome = true → DRComponentInput h (E.split M).residual)
    (dr' : DR22 ((E.split M).normalized.ordered h) (fixedLabels (E.split M).residual)
      (width (E.split M).residual)) : E.OriginalProfile F M := by
  obtain ⟨a,ha⟩ := D5Contact.Formal.Geometry.Odd.squares
    (FiniteQuotient.Recognition.rootCondition nul) (-1 : k)
  have sq : ∃ a : k, a*a = -1 := ⟨a,by simpa only [pow_two] using ha⟩
  have r : E.ReadPoint F M := actualGivenPerf_recoveredFromPrintedLiteralEnds21
    (E.split M) (F.split M) (E.chart M) (F.chart M) (E.split_nz M) (F.split_nz M)
    hNamed hCW hCW' hStacks hStacks' p
    (actualWalkStandardFromPublished31.{0,0} Js Jl Ks Kl Ka Kd).uniform
    (fun _ => sq) (fun _ => sq)
  have hn : Intrinsic.NormalizedInput Star.actualRealAnalytic31 (E.orderA5 M) :=
    Intrinsic.actualRealNormalizedInput_of_publishedEquation7_31 (E.orderA5 M) h7
  have realLaw : Unsuspend.PropositionA5 Star.actualRealAnalytic31
      (E.orderA5 M) (E.orderedA5 M ℝ) :=
    (Intrinsic.proposition Star.actualRealAnalytic31 (E.orderA5 M)
      (E.orderedA5 M ℝ) Intrinsic.preferred_order).mp hn.2
  exact ⟨E.from_ordered_real F M Star.actualRealAnalytic31 scalar realLaw D ch nul ((F.split M).normalized.ordered h)
    cos dr dr' r, ((E.split M).parity_iff (F.split M)).mpr r.2.1⟩

#print axioms originalSupportedPerfToProfileViaPublishedRealCF21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
