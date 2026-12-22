import HigherReconstruction.DiagonalSelectedLiteralRoofContact
import HigherReconstruction.DiagonalSelectedWholeRead
import HigherReconstruction.DiagonalSelectedAttachedLadder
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

omit [CharZero h] in
/-- The exact full splitting chosen by the source gives the quadratic
order condition internally; it is not an extra named roof input. -/
theorem full_order (A : Split h I J) :
    A.potential ∈ IsLocalRing.maximalIdeal (FormalDiagonalHessian.P h I)^2 := by
  let m := IsLocalRing.maximalIdeal (FormalDiagonalHessian.P h I)
  have Xmem (i : I) : MvPowerSeries.X i ∈ m := in_max (MvPowerSeries.constantCoeff_X i)
  have qmem : quadratic h A.o ∈ m^2 := by
    cases ho : A.o with
    | none => simp [quadratic]
    | some i =>
      rw [quadratic,pow_two]
      exact Ideal.mul_mem_mul (Xmem i) (Xmem i)
  have rm := erase_inline_order (∅ : Finset I) A.order
  rw [erase_whole _ (by simp)] at rm
  change (∑ j, MvPowerSeries.X (A.y j) * MvPowerSeries.X (A.w j)) + quadratic h A.o +
    inlineP h (axes A.y A.w A.o) A.h ∈ m^2
  apply Ideal.add_mem _ (Ideal.add_mem _ ?_ qmem)
      (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) rm)
  exact Ideal.sum_mem _ fun j _ => by
    rw [pow_two]
    exact Ideal.mul_mem_mul (Xmem (A.y j)) (Xmem (A.w j))

/-- The left named perfect lift is fed the computed strict end path,
and the cone filtrations use the original signed off-diagonal rows. -/
theorem indexed_left_contact
    (S : Singularity h R₀) (T : Singularity h R₁)
    (e₀ : R₀ ≃ₐ[h] Hyp ((D.restored f q₀ hq₀).change ι).potential)
    (e₁ : R₁ ≃ₐ[h] Hyp ((E.restored f q₁ hq₁).change ι).potential)
    (U : Singularity.Comparison ((D.restored f q₀ hq₀).change ι) e₀ S)
    (V : Singularity.Comparison ((E.restored f q₁ hq₁).change ι) e₁ T)
    (M : Category.{0,0,1} h) (ρ : O → M.Obj) (hc : M.dg.Pretriangulated)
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
    (left : RectifiedOne P₀ g vp S₀ vl M (ρ e))
    (ff : Fibre h R₀ S₀.f) (leftSource : Singularity.FullSource ff S)
    (liftOne : (q : COS.Zigzag (Assemble.dg (S.supported.dg.atLabel S.marked))
                       (Assemble.dg (M.dg.atLabel (ρ e)))) →
       Assemble.Marks M.dg (ρ e) q → Singularity.PointedRoof S M (ρ e))
    (right : Objectwise H g unit R.base → v₁.val = unit t → S₁.f = MvPowerSeries.map ι q₁ →
      S₁.FullValid R.source → StrictMinimal (susp F₁) u₁ R.source → UnitRows u₁ S₁.out →
      CoalChain (susp F₁) (g ∘ (Subtype.val : HomLabel H t t → A)) R.source R.target R.arrow →
      (∀ n, LevelQuasi (susp F₁) (g ∘ (Subtype.val : HomLabel H t t → A)) R.arrow R.target n) →
      Strict u₁ v₁ R.arrow →
      Singularity.PointedRoof T M (ρ t))
    {BA BB BC CC : Type} (Z : Rectifier h BA BB) (Zcone : Rectifier h BC CC)
    (X₂ X₃ : M.Obj)
    (l₂ : AttachedLadder Zcone M (ρ e) (ρ ∘ L.atSlot 2) (R.cells.twist 2)
      ((L.active 2).sort (· ≤ ·)) X₂)
    (l₃ : AttachedLadder Zcone M (ρ t) (ρ ∘ L.atSlot 3) (R.cells.twist 3)
      ((L.active 3).sort (· ≤ ·)) X₃)
    (r₂ : SignedRetract Z M (ρ t) X₂ R.base (R.cells.twist 0) (R.cells.twist 2)
      R.cells.inT R.cells.outT R.cells.homT R.cells.t)
    (r₃ : SignedRetract Z M (ρ e) X₃ R.base (R.cells.twist 1) (R.cells.twist 3)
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
  have n₀ : ((D.restored f q₀ hq₀).change ι).potential ≠ 0 := by
    rw [Split.changed_potential,D.restored_potential]
    intro e
    apply nz₀
    rw [← hq₀,show q₀ = 0 from series_injective ι (e.trans (map_zero _).symm),map_zero]
  have nzF : S₀.f ≠ 0 := by
    rw [qL]
    intro he
    apply n₀
    rw [Split.changed_potential,D.restored_potential,he]
  have leftOrder : S₀.f ∈ IsLocalRing.maximalIdeal (FormalDiagonalHessian.P h I)^2 := by
    rw [qL,← D.restored_potential f q₀ hq₀,← Split.changed_potential]
    exact full_order ((D.restored f q₀ hq₀).change ι)
  have o : Objectwise H g unit P₀.base := same.symm ▸ whole
  have cm : Minimal (g ∘ (Subtype.val : HomLabel H e e → A)) P₀.target :=
    (o.two_corners e e).1
  let actualLeft := oneRoof P₀ g vp S₀ vl cm M (ρ e) left S ff leftSource nzF leftOrder liftOne
  exact D.literal_roof_contact E f ι q₀ q₁ hq₀ hq₁ S T e₀ e₁ U V M ρ hc
    R P₀ L forgetShift g vr vp S₀ S₁ qL qR vl vv same unit whole
    u₀ u₁ v₀ v₁ atE atT strictL strictR srcL srcR unitL unitR
    (fun _ _ _ _ _ _ _ _ _ => actualLeft) right Z X₂ X₃ l₂.ordered l₃.ordered r₂ r₃
    nz₀ nz₁ sq G μ scalar cf P' ex al cmp cos dr dr' ch nul

#print axioms full_order
#print axioms indexed_left_contact
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
