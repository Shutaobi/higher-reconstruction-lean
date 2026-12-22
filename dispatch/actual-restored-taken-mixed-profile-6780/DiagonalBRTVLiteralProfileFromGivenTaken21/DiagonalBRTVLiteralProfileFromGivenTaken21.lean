import HigherReconstruction.DiagonalSelectedTwDerived
import HigherReconstruction.DiagonalBRTVLiteralTakenRestoredMixedProfile21

/-! Return from the restored mixed split profile to the two original
equations. The only packet used is the stated Taken, and the existing
Data supplies the unit and analytic inputs without reselecting it. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Derived
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.Bridge ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open PointRecovery PointRecovery.Morita BRTV
open HHPrimitive HHPrimitive.Anchor
open ResidueDual.Node.Chart (Equation Morse sqrt_neg)
open ResidueDual.Node.Chart.OneWidth
open DiagonalOrdinary
open scoped Classical

universe z
variable {k h l : Type} [Field k] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l]
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type z} [Field K] [LinearOrder K]
  {R S : Type} [CommRing R] [CommRing S]
  [_root_.Algebra k R] [_root_.Algebra k S] [IsLocalRing R] [IsLocalRing S]
  {Z : Singularity k R} {W : Singularity k S}
  {J₀ J₁ : ℤ → Type} [∀ n, Fintype (J₀ n)] [∀ n, Fintype (J₁ n)]

theorem profile_of_given_taken21
    (E : Equation k I R) (F : Equation k J S) (M : Morse k)
    (d : Data E F M Z h l K)
    {r : Route W.supported Z.supported} {T : Z.supported.Obj}
    (a : Singularity.AtRegular (S:=Z) (S':=W) r
      (E.split M).normalized.cols (F.split M).normalized.cols T)
    (A : SplitRecord (E.split M).normalized.cols J₀)
    (B : SplitRecord (F.split M).normalized.cols J₁)
    {pre : Subfield k} (q : a.Taken A B pre h) : E.OriginalProfile F M := by
  let P := E.split M
  let Q := F.split M
  have np : P.potential ≠ 0 := E.split_nz M
  have nq : Q.potential ≠ 0 := F.split_nz M
  have answer : P.SameProfile Q :=
    sameProfile_on_restored_taken21 P Q a A B q d.charts d.unit d.adj np nq
      (fun _ => sqrt_neg d.roots) d.G d.μ d.scalar d.cf (Q.normalized.ordered h)
      (Kadeishvili.existence d.ex) (Crossing.transport d.al) d.cmp d.cos d.dr d.dr' d.ch d.nul
  exact (E.profile_iff F M).mpr answer

#print axioms profile_of_given_taken21
end HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Derived
end
