import HigherReconstruction.PaperJoins.Sec021OriginalFourFromKellerPerfectAndSameSizeLaw
import HigherReconstruction.HRMarkedCFOriginalCommonFieldSelector31

/-! The original printed four-condition endpoint, on an actual common
coefficient field of the original k and the real CF weights. The field
exists over their same canonical prime field, and its left inclusion supplies
the countable-subfield universal datum. Neither an independent Core.change,
an arbitrary real scalar map, nor an embedding of the full k into ℂ is
postulated. The remaining formality/DR statements have exactly the
same chosen coefficient field. -/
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
open ResidueDual.Node.Chart (Equation Morse fixedLabels originalCFCommonCore31)
open ResidueDual.Node.Chart.OneWidth
open Hyperbolic Fibre HHPrimitive

variable {k I J R R' : Type} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing R] [CommRing R'] [_root_.Algebra k R] [_root_.Algebra k R']
  [IsLocalRing R] [IsLocalRing R']

set_option maxHeartbeats 1800000 in
/-- The actual field choice and both prime-compatible scalars are produced,
not inputs, in this statement of the paper's original four conditions. -/
theorem originalFourConditionsViaActualCommonCFField21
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
    (h7 : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31
      (E.orderA5 M))
    (ch : Moser.AffineZariski.ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (ex : Kadeishvili.{0,0} k) (crossing : Crossing.{0,0} k)
    (period : Hyperbolic.Periodicity k)
    (takE : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R) (Fintype.card I - 1))
    (takF : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R') (Fintype.card J - 1)) :
    let D := Classical.choice (cfCommonCoefficientField_exists31 k ℝ)
    letI : CharZero D.L := cfCommonCoefficientField_charZero31 D
    ∀ (_unique : Uniqueness.{0,0} D.L)
      (_cos : Graph.COS41.{0,0} D.L)
      (_dr : (E.split M).o.isSome = true → DRComponentInput D.L (E.split M).residual)
      (_dr' : DR22 ((E.split M).normalized.ordered D.L) (fixedLabels (E.split M).residual)
        (width (E.split M).residual)),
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
      (c₃ ↔ Nonempty (rings E.F ((Fintype.card J - Fintype.card I) / 2) ≃ₐ[k] rings F.F ((Fintype.card I - Fintype.card J) / 2))) := by
  intro D unique cos dr dr'
  letI : CharZero D.L := cfCommonCoefficientField_charZero31 D
  exact originalFourConditionsFromKellerPerfectAndSameSizeLaw21 E F M
    hNamed hCW hCW' hStacks hStacks' Js Jl Ks Kl Kperfect D.right h7
    (originalCFCommonCore31 D ex crossing (@unique)) ch nul (@cos) dr dr' period takE takF

#print axioms originalFourConditionsViaActualCommonCFField21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
