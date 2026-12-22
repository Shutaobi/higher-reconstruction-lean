import HigherReconstruction.DiagonalSelectedTwContact

/-! Expose the very transported Morita pair constructed in same_twist_contact,
before ordered contact or field descent. The two original roofs and both
mutual hull witnesses are unchanged. -/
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
variable {k k₀ h l : Type} [Field k] [Field k₀] [Field h] [Field l]
  [CharZero h] [CharZero l]
  {I I' J J' : Type} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype I'] [DecidableEq I'] [Fintype J']
  (D : Split k I J) (E : Split k I' J')
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8500


variable (f : k₀ →+* k) (ι : k₀ →+* h) (q₀ : P k₀ I) (q₁ : P k₀ I')
    (hq₀ : MvPowerSeries.map f q₀ = D.potential)
    (hq₁ : MvPowerSeries.map f q₁ = E.potential)

variable {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁]
  [_root_.Algebra h R₀] [_root_.Algebra h R₁] [IsLocalRing R₀] [IsLocalRing R₁]


variable {O A : Type} {H : Incidence A O} {e t : O} {N : ℕ}
  {F₀ F₁ : ℤ → Type} [∀ n, Fintype (F₀ n)] [∀ n, Fintype (F₁ n)]

def same_twist_transported_morita21
    (S : Singularity h R₀) (T : Singularity h R₁)
    (e₀ : R₀ ≃ₐ[h] Hyp ((D.restored f q₀ hq₀).change ι).potential)
    (e₁ : R₁ ≃ₐ[h] Hyp ((E.restored f q₁ hq₁).change ι).potential)
    (U : Singularity.Comparison ((D.restored f q₀ hq₀).change ι) e₀ S)
    (V : Singularity.Comparison ((E.restored f q₁ hq₁).change ι) e₁ T)
    (C M : Category.{0,0,1} h) (objects : O → C.Obj)
    (Y : C.dg.Embedding M.dg) (hc : M.dg.Pretriangulated)
    (R : ChosenGenerator h A (Sigma F₁) N H t)
    (P₀ : AnchoredArrow h A (Sigma F₀) H e)
    (L : Layout O N) (forgetShift : O → O) (g : A → ℤ)
    (vr : R.Valid L forgetShift e g (susp F₁)) (vp : P₀.Valid g (susp F₀))
    (S₀ : SideData h I false F₀) (S₁ : SideData h I' false F₁)
    (qL : S₀.f = MvPowerSeries.map ι q₀) (qR : S₁.f = MvPowerSeries.map ι q₁)
    (vl : S₀.FullValid P₀.source) (vv : S₁.FullValid R.source)
    (same : P₀.base = R.base) (unit : O → A) (whole : Objectwise H g unit R.base)
    (family : UniversalFamily g unit R.base whole C objects)
    (left : FixedUniversalLeg P₀ g vp S₀ vl C objects (family.r e e))
    (right : FixedUniversalLeg R.diagonalAnchor g
      (R.diagonalAnchor_valid L forgetShift g vr) S₁ vv C objects (family.r t t))
    (ff : Fibre h R₀ S₀.f) (leftSource : Singularity.FullSource ff S)
    (ft : Fibre h R₁ S₁.f) (rightSource : Singularity.FullSource ft T)
    (liftLeft : (p : COS.Zigzag (Assemble.dg (S.supported.dg.atLabel S.marked))
        (Assemble.dg (M.dg.atLabel (Y.obj (objects e))))) →
       Assemble.Marks M.dg (Y.obj (objects e)) p → Singularity.PointedRoof S M (Y.obj (objects e)))
    (liftRight : (p : COS.Zigzag (Assemble.dg (T.supported.dg.atLabel T.marked))
        (Assemble.dg (M.dg.atLabel (Y.obj (objects t))))) →
       Assemble.Marks M.dg (Y.obj (objects t)) p → Singularity.PointedRoof T M (Y.obj (objects t)))
    (grid : FiniteTw.Grid C objects)
    (push : FiniteTw.Whole grid family)
    (marks : FiniteTw.Whole.SlotMarks L forgetShift H g unit R.base)
    (tm : ActiveRows.Mark L unit t 0 R.cells.t)
    (em : ActiveRows.Mark L unit e 1 R.cells.e)
    (nz₀ : D.potential ≠ 0) (nz₁ : E.potential ≠ 0) :
    TransportedMorita (R₀:=R₀) (R₁:=R₁) D E f ι q₀ q₁ hq₀ hq₁ := by
  let ar := R.diagonalAnchor
  let av := R.diagonalAnchor_valid L forgetShift g vr
  let lu := FixedUniversalLeg.atUniversal P₀ g vp S₀ vl C objects _ left (family.quasi e e)
  let ru := FixedUniversalLeg.atUniversal ar g av S₁ vv C objects _ right (family.quasi t t)
  let lEdge := AtUniversalUnit.toRectified P₀ g vp S₀ vl C M objects lu Y
  let rEdge := AtUniversalUnit.toRectified ar g av S₁ vv C M objects ru Y
  have nzF : S₁.f ≠ 0 := by
    rw [qR]
    intro hq
    apply nz₁
    rw [← hq₁,show q₁ = 0 from series_injective ι (hq.trans (map_zero _).symm),map_zero]
  have rightOrder : S₁.f ∈ IsLocalRing.maximalIdeal (FormalDiagonalHessian.P h I')^2 := by
    rw [qR,← E.restored_potential f q₁ hq₁,← Split.changed_potential]
    exact full_order ((E.restored f q₁ hq₁).change ι)
  have cm : Minimal (g ∘ (Subtype.val : HomLabel H t t → A)) ar.target :=
    (whole.two_corners t t).1
  let actualRight := oneRoof ar g av S₁ vv cm M (Y.obj (objects t)) rEdge
    T ft rightSource nzF rightOrder liftRight
  have n₀ : ((D.restored f q₀ hq₀).change ι).potential ≠ 0 := by
    rw [Split.changed_potential,D.restored_potential]
    intro p
    apply nz₀
    rw [← hq₀,show q₀ = 0 from series_injective ι (p.trans (map_zero _).symm),map_zero]
  have n₁ : ((E.restored f q₁ hq₁).change ι).potential ≠ 0 := by
    rw [Split.changed_potential,E.restored_potential]
    intro p
    apply nz₁
    rw [← hq₁,show q₁ = 0 from series_injective ι (p.trans (map_zero _).symm),map_zero]
  have nzL : S₀.f ≠ 0 := by
    rw [qL]
    intro p
    apply n₀
    rw [Split.changed_potential,D.restored_potential,p]
  have leftOrder : S₀.f ∈ IsLocalRing.maximalIdeal (FormalDiagonalHessian.P h I)^2 := by
    rw [qL,← D.restored_potential f q₀ hq₀,← Split.changed_potential]
    exact full_order ((D.restored f q₀ hq₀).change ι)
  have o : Objectwise H g unit P₀.base := same.symm ▸ whole
  have cL : Minimal (g ∘ (Subtype.val : HomLabel H e e → A)) P₀.target :=
    (o.two_corners e e).1
  let actualLeft := oneRoof P₀ g vp S₀ vl cL M (Y.obj (objects e)) lEdge
    S ff leftSource nzL leftOrder liftLeft
  have hull := push.actual_hulls Y L forgetShift e t R.cells hc vr.chosen
    vr.incidence vr.thick marks tm em
  let Q : Singularity.CommonHull S T :=
    ⟨M,Y.obj (objects e),Y.obj (objects t),actualLeft.realizes hc (U.eligible n₀),
      actualRight.realizes hc (V.eligible n₁),hull.1,hull.2⟩
  exact ⟨e₀,e₁,S,T,U,V,Q.onPerfect U V n₀ n₁⟩

#print axioms same_twist_transported_morita21
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
