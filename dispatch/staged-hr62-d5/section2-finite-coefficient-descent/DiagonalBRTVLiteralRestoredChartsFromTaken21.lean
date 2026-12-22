import HigherReconstruction.DiagonalSelectedTwActual

/-! Prepare the two geometric charts on exactly the restored equations
of a given Taken packet. This does not enter the mixed contact
calculation and cannot select a different field or regular object. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.SelectedCells
open PointRecovery PointRecovery.Morita BRTV
open HHPrimitive HHPrimitive.Anchor
variable {k h : Type} [Field k] [Field h] [CharZero k]
  {I I' J J' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  [Fintype J] [Fintype J']
  {R R' : Type} [CommRing R] [CommRing R']
  [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']
  {Z : Singularity k R} {W : Singularity k R'}
  {J₀ J₁ : ℤ → Type} [∀ n, Fintype (J₀ n)] [∀ n, Fintype (J₁ n)]

theorem restoredCharts_from_given_taken21
    (D : Split k I J) (E : Split k I' J')
    {r : Route W.supported Z.supported} {T : Z.supported.Obj}
    (a : Singularity.AtRegular (S:=Z) (S':=W) r D.normalized.cols E.normalized.cols T)
    (A : SplitRecord D.normalized.cols J₀) (B : SplitRecord E.normalized.cols J₁)
    {pre : Subfield k} (q : a.Taken A B pre h)
    (np : D.potential ≠ 0) (nq : E.potential ≠ 0) (charts : GeometricAt h) :
    let V := leftOver D E A B q
    let U := rightOver D E A B q
    letI : IsLocalRing (Hyp V.potential) := quotient_local _ (full_order V)
    letI : IsLocalRing (Hyp U.potential) := quotient_local _ (full_order U)
    V.potential ≠ 0 ∧ U.potential ≠ 0 ∧
      ∃ (Z₀ : Singularity h (Hyp V.potential)) (Z₁ : Singularity h (Hyp U.potential)),
        BRTVon Z₀ ∧ BRTVon Z₁ := by
  let V := leftOver D E A B q
  let U := rightOver D E A B q
  have nv : V.potential ≠ 0 :=
    D.regularSplit.nz_after q.p.base.subtype q.p.ι q.p.U.f
      (first_return D E A B q) (D.preserves_nonzero np)
  have nu : U.potential ≠ 0 :=
    E.regularSplit.nz_after q.p.base.subtype q.p.ι q.p.V.f
      (second_return D E A B q) (E.preserves_nonzero nq)
  letI : IsLocalRing (Hyp V.potential) := quotient_local _ (full_order V)
  letI : IsLocalRing (Hyp U.potential) := quotient_local _ (full_order U)
  obtain ⟨Z₀,bs⟩ := charts _ nv (full_order V)
  obtain ⟨Z₁,bt⟩ := charts _ nu (full_order U)
  exact ⟨nv,nu,Z₀,Z₁,bs,bt⟩

#print axioms restoredCharts_from_given_taken21
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
