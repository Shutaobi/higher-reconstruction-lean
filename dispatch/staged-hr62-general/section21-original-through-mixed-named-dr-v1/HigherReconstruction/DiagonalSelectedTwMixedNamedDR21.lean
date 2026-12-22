import HigherReconstruction.DiagonalSelectedTwMixed
import HigherReconstruction.DiagonalSelectedSameTwistTransportedPair21
import HigherReconstruction.DiagonalSelectedTransportedNamedDRContact21

/-! Use the same chosen mixed pair and marked roofs. Only ordered contact
is switched to the two exact named simplicial inverses; the field and
the transported comparison are still computed from the same Taken d. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.Bridge Moser.AffineZariski
open PointRecovery.Morita BRTV
open HHPrimitive
open ContactDescent.Small.SelectedCells HHBarMap BarTriangular BarVariation BarCoderivation Characteristic.Unfold
open Characteristic.K.HExt.Unary.Monomial
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle
open Motion Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
universe z
variable {k k₀ h l : Type} [Field k] [Field k₀] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l]
  {I I' J J' : Type} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype I'] [DecidableEq I'] [Fintype J']
  (D : Split k I J) (E : Split k I' J')
variable {K : Type z} [Field K] [LinearOrder K]
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8500



open HHPrimitive.Anchor.Local (LHInput)
open Singularity
open ContactDescent.Small.SelectedCells.FiniteTw
variable {F₀ F₁ : ℤ → Type} [∀ n, Fintype (F₀ n)] [∀ n, Fintype (F₁ n)]
    (A : SplitRecord D.normalized.cols F₀) (B : SplitRecord E.normalized.cols F₁)
    {R R' : Type} [CommRing R] [CommRing R']
    [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']
    {Z : Singularity k R} {Z' : Singularity k R'}

variable {r : Route Z'.supported Z.supported} {T₀ : Z.supported.Obj}
    {a : AtRegular (S:=Z) (S':=Z') r D.normalized.cols E.normalized.cols T₀}
    {pre : Subfield k} (d : a.Taken A B pre h)

variable {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁]
  [_root_.Algebra h R₀] [_root_.Algebra h R₁] [IsLocalRing R₀] [IsLocalRing R₁]

theorem through_mixed_from_named_dr21
    (S : Singularity h R₀) (T : Singularity h R₁)
    (e₀ : R₀ ≃ₐ[h] Hyp (leftOver D E A B d).potential)
    (e₁ : R₁ ≃ₐ[h] Hyp (rightOver D E A B d).potential)
    (bs : BRTVon S) (bt : BRTVon T)
    (C M : Category.{0,0,1} h) (objects : ShiftRows.Slot.{0} → C.Obj)
    (Y : C.dg.Embedding M.dg) (hc : M.dg.Pretriangulated) (idc : Table.Karoubi.closed M.dg)
    (u : Composable.UnitData (FiniteTw.choose C objects) d.p.all_rows)
    (cosAdj : COSat h) (ks : KellerAt S M) (kt : KellerAt T M)
    (nz₀ : D.potential ≠ 0) (nz₁ : E.potential ≠ 0)
    (sq : D.o.isSome = true ∨ E.o.isSome = true → ∃ a : h, a*a = -1)
    (G : Hoch.Standard.{0,0} h)
    (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels (leftOver D E A B d).residual) ((leftOver D E A B d).normalized.ordered l))
    (P' : Palette h (rightOver D E A B d).residual)
    (crossing : Crossing.{0,0} h) (cmp : Uniqueness.{0,0} h) (cos : Graph.COS41.{0,0} h)
    (dTaylor : (leftOver D E A B d).normalized.OriginalSelectedTaylorDR31 μ scalar cf)
    (dOdd : (leftOver D E A B d).normalized.OriginalSelectedOddDR31)
    (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k) :

    Fintype.card D.residual = Fintype.card E.residual ∧
      D.o.isSome = E.o.isSome ∧ Contact D.h E.h := by
  have z₀ : (leftOver D E A B d).potential ≠ 0 :=
    D.regularSplit.nz_after _ _ _ (first_return D E A B d) (D.preserves_nonzero nz₀)
  have z₁ : (rightOver D E A B d).potential ≠ 0 :=
    E.regularSplit.nz_after _ _ _ (second_return D E A B d) (E.preserves_nonzero nz₁)
  obtain ⟨⟨U⟩,ff,⟨leftSource⟩⟩ := both_charts _ S bs e₀ z₀ _ (first_recovered D E A B d)
  obtain ⟨⟨V⟩,ft,⟨rightSource⟩⟩ := both_charts _ T bt e₁ z₁ _ (second_recovered D E A B d)
  obtain ⟨left⟩ := d.left_leg u (cosAdj _ _ d.p.left_min).some
  obtain ⟨right⟩ := d.right_leg u (cosAdj _ _ d.p.right_min).some
  let W : TransportedMorita (R₀:=R₀) (R₁:=R₁) D.regularSplit E.regularSplit
      d.p.base.subtype d.p.ι d.p.U.f d.p.V.f
      (first_return D E A B d) (second_return D E A B d) :=
    D.regularSplit.same_twist_transported_morita21 E.regularSplit
    d.p.base.subtype d.p.ι d.p.U.f d.p.V.f (first_return D E A B d) (second_return D E A B d)
    S T e₀ e₁ U V C M objects Y hc (d.p.Q.change d.p.ι) (d.p.P.change d.p.ι)
    d.L ShiftRows.orig a.rows.some.labels.degree d.p.right_valid d.p.left_valid
    (d.p.U.change d.p.ι) (d.p.V.change d.p.ι) rfl rfl d.p.u_valid d.p.v_valid
    d.p.aligned a.rows.some.unitLabel d.p.all_rows u.family left right
    ff leftSource ft rightSource
    (fun p hp => (ks (U.eligible z₀) hc idc _ p hp).some)
    (fun p hp => (kt (V.eligible z₁) hc idc _ p hp).some)
    _ u.whole d.p.slots d.p.markedT d.p.markedE
      (D.preserves_nonzero nz₀) (E.preserves_nonzero nz₁)
  obtain ⟨rank,par,c⟩ := D.regularSplit.contact_via_transported_from_named_dr21
    E.regularSplit d.p.base.subtype d.p.ι d.p.U.f d.p.V.f
    (first_return D E A B d) (second_return D E A B d) W
    (D.preserves_nonzero nz₀) (E.preserves_nonzero nz₁) sq G μ scalar cf P' crossing cmp cos
    dTaylor dOdd ch nul
  exact ⟨rank,par,D.residual_contact.trans (c.trans E.residual_contact.symm)⟩

#print axioms through_mixed_from_named_dr21
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
