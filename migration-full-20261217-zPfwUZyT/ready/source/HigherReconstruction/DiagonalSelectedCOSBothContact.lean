import HigherReconstruction.DiagonalSelectedCOSPair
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
  [CharZero h] [CharZero l]
  {I I' J J' : Type} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype I'] [DecidableEq I'] [Fintype J']
  (D : Split k I J) (E : Split k I' J')
variable {K : Type z} [Field K] [LinearOrder K]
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

/-- Both original anchors use the same universal whole unit family and
the same perfect embedding. The right mark is the selected T, not a
new choice or an identification with E. Each single-generator lift is
applied only to its own actual strict end path. -/
theorem shared_unit_contact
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
    (u₀ : Sigma F₀) (u₁ : Sigma F₁) (v₀ : HomLabel H e e) (v₁ : HomLabel H t t)
    (atE : v₀.val = unit e) (atT : v₁.val = unit t)
    (strictL : Strict u₀ v₀ P₀.arrow) (strictR : Strict u₁ v₁ R.arrow)
    (srcL : StrictMinimal (susp F₀) u₀ P₀.source)
    (srcR : StrictMinimal (susp F₁) u₁ R.source)
    (unitL : UnitRows u₀ S₀.out) (unitR : UnitRows u₁ S₁.out)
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
    {BA BB BC CC : Type} (Z : Rectifier h BA BB) (Zcone : Rectifier h BC CC)
    (X₂ X₃ : M.Obj)
    (l₂ : AttachedLadder Zcone M (Y.obj (objects e)) ((Y.obj ∘ objects) ∘ L.atSlot 2) (R.cells.twist 2)
      ((L.active 2).sort (· ≤ ·)) X₂)
    (l₃ : AttachedLadder Zcone M (Y.obj (objects t)) ((Y.obj ∘ objects) ∘ L.atSlot 3) (R.cells.twist 3)
      ((L.active 3).sort (· ≤ ·)) X₃)
    (r₂ : SignedRetract Z M (Y.obj (objects t)) X₂ R.base (R.cells.twist 0) (R.cells.twist 2)
      R.cells.inT R.cells.outT R.cells.homT R.cells.t)
    (r₃ : SignedRetract Z M (Y.obj (objects e)) X₃ R.base (R.cells.twist 1) (R.cells.twist 3)
      R.cells.inE R.cells.outE R.cells.homE R.cells.e)
    (nz₀ : D.potential ≠ 0) (nz₁ : E.potential ≠ 0)
    (sq : D.o.isSome = true ∨ E.o.isSome = true → ∃ a : h, a*a = -1)
    (G : Hoch.Standard.{0,0} h)
    (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels ((D.restored f q₀ hq₀).change ι).residual) (((D.restored f q₀ hq₀).change ι).normalized.ordered l))
    (P' : Palette h ((E.restored f q₁ hq₁).change ι).residual)
    (ex : Existence h ((D.restored f q₀ hq₀).change ι).residual) (al : Along h ((D.restored f q₀ hq₀).change ι).residual ((E.restored f q₁ hq₁).change ι).residual)
    (cmp : Uniqueness.{0,0} h) (cos : Graph.COS41.{0,0} h)
    (dr : ((D.restored f q₀ hq₀).change ι).o.isSome = true → DRComponentInput h ((D.restored f q₀ hq₀).change ι).residual)
    (dr' : DR22 (((D.restored f q₀ hq₀).change ι).normalized.ordered h) (fixedLabels ((D.restored f q₀ hq₀).change ι).residual) (width ((D.restored f q₀ hq₀).change ι).residual))
    (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k) :
    Fintype.card D.residual = Fintype.card E.residual ∧
      D.o.isSome = E.o.isSome ∧ Contact D.h E.h := by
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
  exact D.indexed_left_contact E f ι q₀ q₁ hq₀ hq₁ S T e₀ e₁ U V M (Y.obj ∘ objects) hc
    R P₀ L forgetShift g vr vp S₀ S₁ qL qR vl vv same unit whole
    u₀ u₁ v₀ v₁ atE atT strictL strictR srcL srcR unitL unitR
    lEdge ff leftSource liftLeft (fun _ _ _ _ _ _ _ _ _ => actualRight) Z Zcone X₂ X₃ l₂ l₃ r₂ r₃
    nz₀ nz₁ sq G μ scalar cf P' ex al cmp cos dr dr' ch nul

#print axioms shared_unit_contact
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
