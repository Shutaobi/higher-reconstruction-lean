import HigherReconstruction.PaperJoins.Sec031GivenSupportedPerfPhysicalProfileFixedAmbient
import HigherReconstruction.DiagonalWalkActualStandardFromPublished31
import HigherReconstruction.DiagonalSelectedTwOriginal
import HigherReconstruction.NBRoot

/-! The supported SY path is over k; the physical integral is over l.
Only the auxiliary field h receives l.  No scalar map k → h or l → k is chosen. -/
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
  (CF9CofreeCoordinates31)
open ResidueDual.Node.Chart (Equation Morse fixedLabels)
open ResidueDual.Node.Chart.OneWidth

variable {k h l I J R R' : Type} [Field k] [CharZero k]
  [Field h] [CharZero h] [Field l] [CharZero l] [LinearOrder l]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing R] [CommRing R'] [_root_.Algebra k R] [_root_.Algebra k R']
  [IsLocalRing R] [IsLocalRing R']
  {S T : Type} [AddCommGroup S] [Module l S] [AddCommGroup T] [Module l T]

theorem originalSupportedPerfToProfileViaAuxiliaryField21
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
    (scalar : l →+* h) (pos : (0:l)<1) (τ : l) (hτ : τ ≠ 0)
    (mass : (b m : ℕ) → Top b m → l)
    (moments : ∀ b m c, NativeMomentSingleDonor31.rows l b m c = 0 →
      NativeMomentSingleDonor31.masses τ (mass b m) c = 0)
    (C : CF9CofreeCoordinates31 l (E.split M).residual S T
      (fixedLabels (E.split M).residual) ((E.split M).normalized.ordered l))
    (linear9 : C.LiteralCorestriction31 mass) (hCF : C.QD.comp C.U = C.U.comp C.QT)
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
  obtain ⟨μ,_,_,_,hm⟩ :=
    NativeMomentSingleDonor31.actual_global_chart31 pos τ hτ mass moments
  have realLaw : Unsuspend.PropositionA5 μ (E.orderA5 M) (E.orderedA5 M l) := by
    apply (Unsuspend.dictionary μ (fixedLabels (E.split M).residual)
      ((E.split M).normalized.ordered l)).mpr
    exact C.actualA5_of_pointed_Q31 μ mass hm linear9 hCF
  exact ⟨E.from_ordered_real F M μ scalar realLaw D ch nul ((F.split M).normalized.ordered h)
    cos dr dr' r, ((E.split M).parity_iff (F.split M)).mpr r.2.1⟩

#print axioms originalSupportedPerfToProfileViaAuxiliaryField21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
