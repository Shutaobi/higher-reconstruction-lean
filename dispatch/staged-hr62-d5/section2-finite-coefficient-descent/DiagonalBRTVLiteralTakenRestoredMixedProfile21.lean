import HigherReconstruction.DiagonalBRTVLiteralConfinedMixedProfile21
import HigherReconstruction.DiagonalBRTVLiteralRestoredChartsFromTaken21

/-! Apply the confined comparison to the two actual 6747 restored quotients.
The chart maps are identities on those quotients, and the input Taken packet,
its field embedding, and the unit's ordered family stay unchanged. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.Bridge Moser.AffineZariski
open PointRecovery PointRecovery.Morita BRTV HHPrimitive HHPrimitive.Anchor
open ContactDescent.Small.SelectedCells HHBarMap BarTriangular BarVariation BarCoderivation Characteristic.Unfold
open ContactDescent.Small.SelectedCells.FiniteTw
open Characteristic.K.HExt.Unary.Monomial
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle
open Motion Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
open scoped Classical

universe z
variable {k h l : Type} [Field k] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l]
  {I I' J J' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  [Fintype J] [Fintype J'] {K : Type z} [Field K] [LinearOrder K]
  {R R' : Type} [CommRing R] [CommRing R']
  [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']
  {Z : Singularity k R} {W : Singularity k R'}
  {J₀ J₁ : ℤ → Type} [∀ n, Fintype (J₀ n)] [∀ n, Fintype (J₁ n)]

theorem sameProfile_on_restored_taken21
    (D : Split k I J) (E : Split k I' J')
    {r : Route W.supported Z.supported} {T : Z.supported.Obj}
    (a : Singularity.AtRegular (S:=Z) (S':=W) r D.normalized.cols E.normalized.cols T)
    (A : SplitRecord D.normalized.cols J₀) (B : SplitRecord E.normalized.cols J₁)
    {pre : Subfield k} (q : a.Taken A B pre h)
    (charts : GeometricAt h)
    (units : Direct.Small.UnitAt h) (adj : COSat h)
    (np : D.potential ≠ 0) (nq : E.potential ≠ 0)
    (sq : D.o.isSome = true ∨ E.o.isSome = true → ∃ x : h, x*x = -1)
    (G : Hoch.Standard.{0,0} h)
    (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels (leftOver D E A B q).residual)
      ((leftOver D E A B q).normalized.ordered l))
    (P' : Palette h (rightOver D E A B q).residual)
    (ex : Existence h (leftOver D E A B q).residual)
    (al : Along h (leftOver D E A B q).residual (rightOver D E A B q).residual)
    (cmp : Uniqueness.{0,0} h) (cos : Graph.COS41.{0,0} h)
    (dr : (leftOver D E A B q).o.isSome = true →
      DRComponentInput h (leftOver D E A B q).residual)
    (dr' : DR22 ((leftOver D E A B q).normalized.ordered h)
      (fixedLabels (leftOver D E A B q).residual) (width (leftOver D E A B q).residual))
    (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k) :
    D.SameProfile E := by
  let V := leftOver D E A B q
  let U := rightOver D E A B q
  letI : IsLocalRing (Hyp V.potential) := quotient_local _ (full_order V)
  letI : IsLocalRing (Hyp U.potential) := quotient_local _ (full_order U)
  obtain ⟨_,_,Z₀,Z₁,bs,bt⟩ := restoredCharts_from_given_taken21 D E a A B q np nq charts
  let eV : Hyp V.potential ≃ₐ[h] Hyp V.potential := AlgEquiv.refl
  let eU : Hyp U.potential ≃ₐ[h] Hyp U.potential := AlgEquiv.refl
  exact sameProfile_from_confined_taken21 (R₀:=Hyp V.potential) (R₁:=Hyp U.potential)
    D E A B q Z₀ Z₁ eV eU bs bt units adj np nq sq G μ scalar cf P' ex al cmp cos dr dr' ch nul

#print axioms sameProfile_from_confined_taken21
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
