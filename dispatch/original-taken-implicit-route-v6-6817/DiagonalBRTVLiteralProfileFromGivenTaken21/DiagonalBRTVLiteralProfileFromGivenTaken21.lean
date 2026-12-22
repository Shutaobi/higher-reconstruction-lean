import HigherReconstruction.DiagonalSelectedTwDerived
import HigherReconstruction.DiagonalBRTVLiteralTakenOriginalPalettes21

/-! Specialize the named given-Taken site to the two original Morse
splits. Neither the old multi-step dependent telescope nor the restored
coefficient reads are built under these concrete expressions. -/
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
    (d : Data E F M Z h l K) :
    takenConclusion21 (Z:=Z) (W:=W) (E.split M) (F.split M) h J₀ J₁
      (E.OriginalProfile F M) := by
  let P := E.split M
  let Q := F.split M
  have np : P.potential ≠ 0 := E.split_nz M
  have nq : Q.potential ≠ 0 := F.split_nz M
  have finish : P.SameProfile Q → E.OriginalProfile F M :=
    (E.profile_iff F M).mpr
  refine fun {r T} => ?_
  exact takenConclusion_of_original_palettes21 (Z:=Z) (W:=W) (J₀:=J₀) (J₁:=J₁)
    P Q d.charts d.unit d.adj np nq (fun _ => sqrt_neg d.roots) d.G d.μ d.scalar
    d.cf (Q.normalized.ordered h) (Kadeishvili.existence d.ex) (Crossing.transport d.al)
    d.cmp d.cos d.dr d.dr' d.ch d.nul finish (r:=r) (T:=T)

#print axioms profile_of_given_taken21
end HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Derived
end
