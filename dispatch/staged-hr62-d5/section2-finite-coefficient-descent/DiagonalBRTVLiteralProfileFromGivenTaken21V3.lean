import HigherReconstruction.DiagonalSelectedTwDerived

/-! Apply the frozen derived contact tail to the specified taken
packet. The given mixed generation rows and common field are not
selected a second time. Only the existing named analytic inputs
remain, and the pointed roof uses the native right target. -/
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
  have np := E.split_nz M
  have nq := F.split_nz M
  let V := leftOver P Q A B q
  let U := rightOver P Q A B q
  have nv : V.potential ≠ 0 :=
    P.regularSplit.nz_after q.p.base.subtype q.p.ι q.p.U.f
      (first_return P Q A B q) (P.preserves_nonzero np)
  have nu : U.potential ≠ 0 :=
    Q.regularSplit.nz_after q.p.base.subtype q.p.ι q.p.V.f
      (second_return P Q A B q) (Q.preserves_nonzero nq)
  letI : IsLocalRing (Hyp V.potential) := quotient_local _ (full_order V)
  letI : IsLocalRing (Hyp U.potential) := quotient_local _ (full_order U)
  obtain ⟨Z₀,bs⟩ := d.charts _ nv (full_order V)
  obtain ⟨Z₁,bt⟩ := d.charts _ nu (full_order U)
  obtain ⟨L,⟨u⟩⟩ := d.unit q.p.all_rows
  obtain ⟨D,⟨Y⟩,hc,idc⟩ := right_target L
  let C : Category.{0,0,1} h := Confine.raiseCat L
  let objects : ShiftRows.Slot.{0} → C.Obj := Confine.mark L
  let inc : C.dg.Embedding D.dg := Confine.push Y
  let eV : Hyp V.potential ≃ₐ[h] Hyp V.potential := AlgEquiv.refl
  let eU : Hyp U.potential ≃ₐ[h] Hyp U.potential := AlgEquiv.refl
  obtain ⟨_,par,c⟩ := through_mixed P Q A B q Z₀ Z₁ eV eU bs bt
    C D objects inc hc idc u
    d.adj (Replacement.each Z₀ D) (Replacement.each Z₁ D)
    np nq (fun _ => sqrt_neg d.roots) d.G d.μ d.scalar d.cf (Q.normalized.ordered h)
    (Kadeishvili.existence d.ex) (Crossing.transport d.al) d.cmp d.cos d.dr d.dr' d.ch d.nul
  exact (E.profile_iff F M).mpr ⟨c,(P.parity_iff Q).mpr par⟩

#print axioms profile_of_given_taken21
end HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Derived
end
