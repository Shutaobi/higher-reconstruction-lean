import HigherReconstruction.DiagonalSelectedTwOriginalRegular
import HigherReconstruction.DiagonalSelectedTwRightApplication

/-! One original Taken only: use its literal confined many-object unit
and the two specified one-object COS envelopes, not uniform premises. -/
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

theorem sameProfile_from_selected_envelopes21
    (D : Split k I J) (E : Split k I' J')
    {r : Route W.supported Z.supported} {T : Z.supported.Obj}
    {a : Singularity.AtRegular (S:=Z) (S':=W) r D.normalized.cols E.normalized.cols T}
    (A : SplitRecord D.normalized.cols J₀) (B : SplitRecord E.normalized.cols J₁)
    {pre : Subfield k} (q : a.Taken A B pre h)
    (Z₀ : Singularity h R₀) (Z₁ : Singularity h R₁)
    (e₀ : R₀ ≃ₐ[h] Hyp (leftOver D E A B q).potential)
    (e₁ : R₁ ≃ₐ[h] Hyp (rightOver D E A B q).potential)
    (bs : BRTVon Z₀) (bt : BRTVon Z₁)
    (L : Table.{0,0,0} h ShiftRows.Slot.{0})
    (u : Composable.UnitData (Confine.grid L) q.p.all_rows)
    (leftEnv : COSLift.Envelope _ _ q.p.left_min)
    (rightEnv : COSLift.Envelope _ _ q.p.right_min)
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
  obtain ⟨M,⟨Y⟩,hc,idc⟩ := (Direct.Small.right_target (h:=h)) L
  let C : Category.{0,0,1} h := Confine.raiseCat L
  let slots : ShiftRows.Slot.{0} → C.Obj := Confine.mark L
  let incl : C.dg.Embedding M.dg := Confine.push Y
  have un : Composable.UnitData (FiniteTw.choose C slots) q.p.all_rows := u
  have z₀ : (leftOver D E A B q).potential ≠ 0 :=
    D.regularSplit.nz_after _ _ _ (first_return D E A B q) (D.preserves_nonzero np)
  have z₁ : (rightOver D E A B q).potential ≠ 0 :=
    E.regularSplit.nz_after _ _ _ (second_return D E A B q) (E.preserves_nonzero nq)
  obtain ⟨⟨U⟩,ff,⟨fS⟩⟩ := both_charts _ Z₀ bs e₀ z₀ _ (first_recovered D E A B q)
  obtain ⟨⟨V⟩,ft,⟨tS⟩⟩ := both_charts _ Z₁ bt e₁ z₁ _ (second_recovered D E A B q)
  obtain ⟨left⟩ := q.left_leg un leftEnv
  obtain ⟨right⟩ := q.right_leg un rightEnv
  have ks : KellerAt Z₀ M := Replacement.each Z₀ M
  have kt : KellerAt Z₁ M := Replacement.each Z₁ M
  obtain ⟨_,par,c⟩ := D.regularSplit.same_twist_contact E.regularSplit
    q.p.base.subtype q.p.ι q.p.U.f q.p.V.f (first_return D E A B q) (second_return D E A B q)
    Z₀ Z₁ e₀ e₁ U V C M slots incl hc (q.p.Q.change q.p.ι) (q.p.P.change q.p.ι)
    q.L ShiftRows.orig a.rows.some.labels.degree q.p.right_valid q.p.left_valid
    (q.p.U.change q.p.ι) (q.p.V.change q.p.ι) rfl rfl q.p.u_valid q.p.v_valid
    q.p.aligned a.rows.some.unitLabel q.p.all_rows un.family left right ff fS ft tS
    (fun p hp => (ks (U.eligible z₀) hc idc _ p hp).some)
    (fun p hp => (kt (V.eligible z₁) hc idc _ p hp).some)
    _ un.whole q.p.slots q.p.markedT q.p.markedE
    (D.preserves_nonzero np) (E.preserves_nonzero nq) sq G μ scalar cf P' ex al cmp cos dr dr' ch nul
  exact ⟨D.residual_contact.trans (c.trans E.residual_contact.symm), (D.parity_iff E).mpr par⟩

#print axioms sameProfile_from_selected_envelopes21
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
