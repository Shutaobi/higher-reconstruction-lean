import HigherReconstruction.DiagonalBRTVLiteralTakenRestoredMixedProfile21

/-! Audit the precise 6780 restored profile rather than its imported
confined lemma. Name the literal Taken telescope at an abstract split,
so an equation-specialized consumer need not elaborate this dependent
chain under both original Morse expressions in its statement. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.SelectedCells
open PointRecovery PointRecovery.Morita BRTV HHPrimitive HHPrimitive.Anchor

variable {k : Type} [Field k] [CharZero k]
  {I I' J J' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  [Fintype J] [Fintype J']
  {R R' : Type} [CommRing R] [CommRing R']
  [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']
  {Z : Singularity k R} {W : Singularity k R'}

def takenConclusion21
    (D : Split k I J) (E : Split k I' J') (h : Type) [Field h]
    (J₀ J₁ : ℤ → Type) [∀ n, Fintype (J₀ n)] [∀ n, Fintype (J₁ n)]
    (P : Prop) : Prop :=
    ∀ {r : Route W.supported Z.supported} {T : Z.supported.Obj}
      (a : Singularity.AtRegular (S:=Z) (S':=W) r D.normalized.cols E.normalized.cols T)
      (A : SplitRecord D.normalized.cols J₀) (B : SplitRecord E.normalized.cols J₁)
      {pre : Subfield k} (_q : a.Taken A B pre h), P

#print axioms sameProfile_on_restored_taken21
#print axioms takenConclusion21
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
