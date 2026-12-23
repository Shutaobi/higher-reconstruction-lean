import HigherReconstruction.PaperJoins.Sec025OriginalSelectedNormalizedUnits
import HigherReconstruction.PaperJoins.Sec025COSFirstCohomologyOfDocumentedInclusion

/-! Actual same-passage use of COS Proposition 3.5: the precise H map of
the fixed literature inclusion, rather than a supplied comparison table
and arbitrary mixed UnitData. All remaining original hypotheses are visible. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.Bridge Moser.AffineZariski
open PointRecovery PointRecovery.Morita BRTV HHPrimitive HHPrimitive.Anchor
open ContactDescent.Small.SelectedCells HHBarMap BarTriangular BarVariation BarCoderivation Characteristic.Unfold
open ContactDescent.Small.SelectedCells.FiniteTw
open ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.K.HExt.Unary.Monomial
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 190000

universe z
variable {k h l : Type} [Field k] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l]
  {I I' J J' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  [Fintype J] [Fintype J'] {K : Type z} [Field K] [LinearOrder K]
  {R R' : Type} [CommRing R] [CommRing R']
  [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']
  {Z : Singularity k R} {W : Singularity k R'}
  {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁]
  [_root_.Algebra h R₀] [_root_.Algebra h R₁] [IsLocalRing R₀] [IsLocalRing R₁]
  {J₀ J₁ : ℤ → Type} [∀ n, Fintype (J₀ n)] [∀ n, Fintype (J₁ n)]

theorem selectedSameProfileFromCitedSingletonCohomology39
    (D : Split k I J) (E : Split k I' J')
    {r : Route W.supported Z.supported} {T : Z.supported.Obj}
    {a : Singularity.AtRegular (S:=Z) (S':=W) r D.normalized.cols E.normalized.cols T}
    (A : SplitRecord D.normalized.cols J₀) (B : SplitRecord E.normalized.cols J₁)
    {pre : Subfield k} (q : a.Taken A B pre h)
    (Z₀ : Singularity h R₀) (Z₁ : Singularity h R₁)
    (e₀ : R₀ ≃ₐ[h] Hyp (leftOver D E A B q).potential)
    (e₁ : R₁ ≃ₐ[h] Hyp (rightOver D E A B q).potential)
    (bs : BRTVon Z₀) (bt : BRTVon Z₁)
    (cos35 : ∀ (i j : ShiftRows.Slot.{0}) (n : ℤ), Function.Bijective
      ((DiagonalClasses.cls (actualCOSDocumentedCochain39 q.p.all_rows i j) n).comp
        (documentedSingletonCycles39 q.p.all_rows i j n)))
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
  let C := originalCobarDGCategory21 q.p.all_rows
  let objects := fun i : ShiftRows.Slot.{0} => (ULift.up i : C.Obj)
  let u := originalCobarUnitDataFromCitedCohomology39 q.p.all_rows cos35
  exact selectedTwoOriginalNormUnits21 D E A B q Z₀ Z₁ e₀ e₁ bs bt
    (C.dg.full objects) (Confine.data u)
    np nq sq G μ scalar cf P' ex al cmp cos dr dr' ch nul

#print axioms selectedSameProfileFromCitedSingletonCohomology39
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
