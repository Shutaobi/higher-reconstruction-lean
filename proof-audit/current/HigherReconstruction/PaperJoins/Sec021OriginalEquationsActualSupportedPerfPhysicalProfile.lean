import HigherReconstruction.PaperJoins.Sec031GivenSupportedPerfPhysicalProfileFixedAmbient
import HigherReconstruction.DiagonalSelectedTwOriginal

/-! The original equations (not just their normalized split records), on the
same supported SY Morita input. This is the same-ground-field physical call:
no descent of a dg zigzag or embedding of this whole field into ℂ is stated. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian DiagonalMixed DiagonalDGA PointRecovery.Morita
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

variable {k l I J R R' : Type} [Field k] [CharZero k]
  [Field l] [CharZero l] [LinearOrder l]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing R] [CommRing R'] [_root_.Algebra k R] [_root_.Algebra k R']
  [IsLocalRing R] [IsLocalRing R']
  {S T : Type} [AddCommGroup S] [Module l S] [AddCommGroup T] [Module l T]

/-- In the fixed physical realization, (i) gives (ii) for these original
equations, the actual minimally padded quotient rings, and, in equal ambient
dimension only, unpadded contact. The Morita data need not carry either point. -/
theorem originalEquationsOfGivenSupportedPerfPhysicalProfile21
    (E : Equation k I R) (F : Equation k J R') (M : Morse k)
    (roots : HHPrimitive.Block.RootCondition k)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hCW : CW93PublishedFiniteStatement31 k R) (hCW' : CW93PublishedFiniteStatement31 k R')
    (hStacks : Fibre.NativeDepthSingletonExtendStacks090R31 (P k I))
    (hStacks' : Fibre.NativeDepthSingletonExtendStacks090R31 (P k J))
    (p : OnPerfect (actualSYReferenceSingularity31 k (R:=R)).supported
      (actualSYReferenceSingularity31 k (R:=R')).supported)
    (H : Hoch.Uniform.{0,0} k)
    (scalar : l →+* k) (pos : (0:l)<1) (τ : l) (hτ : τ ≠ 0)
    (mass : (b m : ℕ) → Top b m → l)
    (moments : ∀ b m c, NativeMomentSingleDonor31.rows l b m c = 0 →
      NativeMomentSingleDonor31.masses τ (mass b m) c = 0)
    (C : CF9CofreeCoordinates31 l (E.split M).residual S T
      (fixedLabels (E.split M).residual) ((E.split M).normalized.ordered l))
    (linear9 : C.LiteralCorestriction31 mass) (hCF : C.QD.comp C.U = C.U.comp C.QT)
    (ex : Existence k (E.split M).residual)
    (along : Along k (E.split M).residual (F.split M).residual)
    (cmp : Uniqueness.{0,0} k) (cos : Graph.COS41.{0,0} k)
    (dr : (E.split M).o.isSome = true → DRComponentInput k (E.split M).residual)
    (dr' : DR22 ((E.split M).normalized.ordered k) (fixedLabels (E.split M).residual)
      (width (E.split M).residual)) :
    E.OriginalProfile F M ∧ E.MinimalContact F M ∧
      Nonempty (Hyperbolic.rings E.F (E.padLeft F M) ≃ₐ[k]
        Hyperbolic.rings F.F (E.padRight F M)) ∧
      (Fintype.card I = Fintype.card J → Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] R')) := by
  obtain ⟨compared, _, ringIso⟩ :=
    actualGivenPerf_physical_signed_profile21 (E.split M) (F.split M) (E.chart M) (F.chart M)
      (E.split_nz M) (F.split_nz M) hNamed hCW hCW' hStacks hStacks' p H roots scalar pos
      τ hτ mass moments C linear9 hCF ex along cmp cos dr dr'
  have original : E.OriginalProfile F M := (E.profile_iff F M).mpr compared
  have least := E.exact_minimal F M roots original
  refine ⟨original,least,least.2.2.quotient,?_⟩
  intro dim
  have eqn := (E.split M).fixed_ambient (F.split M) roots compared dim
  exact ⟨(E.split_contact M).trans (eqn.trans (F.split_contact M).symm),ringIso dim⟩

#print axioms originalEquationsOfGivenSupportedPerfPhysicalProfile21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
