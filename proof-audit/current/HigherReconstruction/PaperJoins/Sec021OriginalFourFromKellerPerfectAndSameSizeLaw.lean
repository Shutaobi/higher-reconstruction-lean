import HigherReconstruction.PaperJoins.Sec021FourConditionsOnTwoOriginalGeometriesViaPublishedRealCF
import HigherReconstruction.PaperJoins.Sec025AcrossSizeOriginalOrdinaryKellerRightFromLargeLaw
import HigherReconstruction.PaperJoins.Sec025OriginalKellerPerfectGeneratorAtAllPrintedUniverses

/-! Theorem 2.1 on the two given rings. No independent across-size right restriction
and no frozen-Hull split-generation law are inputs: the former is transported on the
actual signed Hochschild collages, the latter follows from the same genuine dg
right-module generator form of Keller. The physical real Eq. (7), external literature
and the remaining descent/formality inputs are retained, not discharged by rewriting. -/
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
open ResidueDual.Node.Chart (Equation Morse fixedLabels)
open ResidueDual.Node.Chart.OneWidth
open Hyperbolic Fibre HHPrimitive

variable {k h I J R R' : Type} [Field k] [CharZero k]
  [Field h] [CharZero h]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing R] [CommRing R'] [_root_.Algebra k R] [_root_.Algebra k R']
  [IsLocalRing R] [IsLocalRing R']

/-- All four printed conditions, the minimal contact statement, and the exact ambient-level balance. -/
theorem originalFourConditionsFromKellerPerfectAndSameSizeLaw21
    (E : Equation k I R) (F : Equation k J R') (M : Morse k)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hCW : CW93PublishedFiniteStatement31 k R) (hCW' : CW93PublishedFiniteStatement31 k R')
    (hStacks : Fibre.NativeDepthSingletonExtendStacks090R31 (P k I))
    (hStacks' : Fibre.NativeDepthSingletonExtendStacks090R31 (P k J))
    (Js : ∀ C : PointRecovery.Morita.Category.{0,0,0} k,
      Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Jl : ∀ C : PointRecovery.Morita.Category.{0,0,1} k,
      Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Ks : OrdinaryKellerGraphLaw31.{0,0,0} k) (Kl : OrdinaryKellerGraphLaw31.{0,0,1} k)
    (Kperfect : KellerActualRepGeneratesOrdinaryRestriction25.{0,0} k)
    (scalar : ℝ →+* h)
    (h7 : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31
      (E.orderA5 M))
    (D : ResidueDual.Node.Chart.Core (k':=h) k)
    (ch : Moser.AffineZariski.ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (cos : Graph.COS41.{0,0} h)
    (dr : (E.split M).o.isSome = true → DRComponentInput h (E.split M).residual)
    (dr' : DR22 ((E.split M).normalized.ordered h) (fixedLabels (E.split M).residual)
      (width (E.split M).residual))
    (period : Hyperbolic.Periodicity k)
    (takE : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R) (Fintype.card I - 1))
    (takF : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R') (Fintype.card J - 1)) :
    let c₁ := Nonempty (OnPerfect (actualSYReferenceSingularity31 k (R:=R)).supported
      (actualSYReferenceSingularity31 k (R:=R')).supported)
    let c₂ := E.OriginalProfile F M
    let c₃ := ∃ m n : ℕ, min m n = 0 ∧ Nonempty (rings E.F m ≃ₐ[k] rings F.F n)
    let c₄ := Nonempty (OnPerfect (actualSYReferenceSingularity31 k (R:=R)).model
      (actualSYReferenceSingularity31 k (R:=R')).model)
    (c₁ ↔ c₂) ∧ (c₂ ↔ c₃) ∧ (c₃ ↔ c₄) ∧ (c₄ ↔ c₁) ∧
      (c₁ → E.MinimalContact F M) ∧
      (c₁ → ∀ n : ℕ, _root_.HigherReconstruction.PrimeGrowth.Hypersurface.Dimension R n →
        _root_.HigherReconstruction.PrimeGrowth.Hypersurface.Dimension R' n →
        Fintype.card I = Fintype.card J ∧ Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] R')) ∧
      (c₃ ↔ Nonempty (rings E.F ((Fintype.card J - Fintype.card I) / 2) ≃ₐ[k] rings F.F ((Fintype.card I - Fintype.card J) / 2))) :=
  originalFourConditionsPublishedRealCFOnTwoOriginalGeometries21
    E F M hNamed hCW hCW' hStacks hStacks' Js Jl Ks Kl
    (originalAcrossOrdinaryKellerFromLargeSameSize25 Kl)
    (kellerActualRepGenerates_to_frozenSplitGeneration25 Kperfect)
    scalar h7 D ch nul cos dr dr' period takE takF

#print axioms originalFourConditionsFromKellerPerfectAndSameSizeLaw21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
