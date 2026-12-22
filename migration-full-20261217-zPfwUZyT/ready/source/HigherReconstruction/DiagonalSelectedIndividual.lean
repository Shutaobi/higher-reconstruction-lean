import HigherReconstruction.DiagonalSelectedTransportedContact
import HigherReconstruction.DiagonalSelectedTwRealization
import HigherReconstruction.KSHull
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.Bridge Moser.AffineZariski
open PointRecovery.Morita BRTV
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

/-- Higher reconstruction takes the two individual perfect realizations in the
same enhanced category, not an assumed paired OnPerfect equivalence. The
local Tw interpretation gives the finite ordered cone ladders and exact
closed retract data; validity of the transported finite matrix equations
then supplies the reciprocal Hull generation proofs. -/
noncomputable def individual_transport
    (S : Singularity h R₀) (T : Singularity h R₁)
    (e₀ : R₀ ≃ₐ[h] Hyp ((D.restored f q₀ hq₀).change ι).potential)
    (e₁ : R₁ ≃ₐ[h] Hyp ((E.restored f q₁ hq₁).change ι).potential)
    (U : Singularity.Comparison ((D.restored f q₀ hq₀).change ι) e₀ S)
    (V : Singularity.Comparison ((E.restored f q₁ hq₁).change ι) e₁ T)
    (M : Category.{0,0,1} h) (ρ : O → M.Obj)
    (R : ChosenGenerator h A (Sigma F₁) N H t)
    (P₀ : AnchoredArrow h A (Sigma F₀) H e)
    (L : Layout O N) (forgetShift : O → O) (g : A → ℤ)
    (vr : R.Valid L forgetShift e g (susp F₁)) (vp : P₀.Valid g (susp F₀))
    (S₀ : SideData h I false F₀) (S₁ : SideData h I' false F₁)
    (qL : S₀.f = MvPowerSeries.map ι q₀) (qR : S₁.f = MvPowerSeries.map ι q₁)
    (vl : S₀.FullValid P₀.source) (vv : S₁.FullValid R.source)
    (same : P₀.base = R.base) (whole : Minimal g R.base)
    (u₀ : Sigma F₀) (u₁ : Sigma F₁) (v₀ : HomLabel H e e) (v₁ : HomLabel H t t)
    (strictL : Strict u₀ v₀ P₀.arrow) (strictR : Strict u₁ v₁ R.arrow)
    (left : P₀.base = R.base → Minimal g R.base → S₀.f = MvPowerSeries.map ι q₀ →
      S₀.FullValid P₀.source → P₀.Valid g (susp F₀) → Strict u₀ v₀ P₀.arrow →
      Singularity.Realizes S M (ρ e))
    (right : Minimal g R.base → S₁.f = MvPowerSeries.map ι q₁ →
      S₁.FullValid R.source →
      CoalChain (susp F₁) (g ∘ (Subtype.val : HomLabel H t t → A)) R.source R.target R.arrow →
      (∀ n, LevelQuasi (susp F₁) (g ∘ (Subtype.val : HomLabel H t t → A)) R.arrow R.target n) →
      Strict u₁ v₁ R.arrow →
      Singularity.Realizes T M (ρ t))
    (X₂ X₃ : M.Obj)
    (l₂ : OrderedCells M (ρ e) (((L.active 2).sort (· ≤ ·)).map (ρ ∘ L.atSlot 2)) X₂)
    (l₃ : OrderedCells M (ρ t) (((L.active 3).sort (· ≤ ·)).map (ρ ∘ L.atSlot 3)) X₃)
    (r₂ : RetractAt M (ρ t) X₂ R.base (R.cells.twist 0) (R.cells.twist 2)
      R.cells.inT R.cells.outT R.cells.homT R.cells.t)
    (r₃ : RetractAt M (ρ e) X₃ R.base (R.cells.twist 1) (R.cells.twist 3)
      R.cells.inE R.cells.outE R.cells.homE R.cells.e)
    (nz₀ : ((D.restored f q₀ hq₀).change ι).potential ≠ 0)
    (nz₁ : ((E.restored f q₁ hq₁).change ι).potential ≠ 0) :
    TransportedMorita (R₀:=R₀) (R₁:=R₁) D E f ι q₀ q₁ hq₀ hq₁ := by
  obtain ⟨byE,byT⟩ := R.reciprocal_hulls vr ρ X₂ X₃ l₂ l₃ r₂ r₃
  let C : Singularity.CommonHull S T :=
    ⟨M,ρ e,ρ t,left same whole qL vl vp strictL,
      right whole qR vv vr.chain (R.coherent L forgetShift e g (susp F₁) vr) strictR,byE,byT⟩
  exact ⟨e₀,e₁,S,T,U,V,C.onPerfect U V nz₀ nz₁⟩

#print axioms individual_transport

/-- This closed application reaches the original residual pair without a
post-point re-selection of the coefficient field or of the generators. -/
theorem individual_contact
    (S : Singularity h R₀) (T : Singularity h R₁)
    (e₀ : R₀ ≃ₐ[h] Hyp ((D.restored f q₀ hq₀).change ι).potential)
    (e₁ : R₁ ≃ₐ[h] Hyp ((E.restored f q₁ hq₁).change ι).potential)
    (U : Singularity.Comparison ((D.restored f q₀ hq₀).change ι) e₀ S)
    (V : Singularity.Comparison ((E.restored f q₁ hq₁).change ι) e₁ T)
    (M : Category.{0,0,1} h) (ρ : O → M.Obj)
    (R : ChosenGenerator h A (Sigma F₁) N H t)
    (P₀ : AnchoredArrow h A (Sigma F₀) H e)
    (L : Layout O N) (forgetShift : O → O) (g : A → ℤ)
    (vr : R.Valid L forgetShift e g (susp F₁)) (vp : P₀.Valid g (susp F₀))
    (S₀ : SideData h I false F₀) (S₁ : SideData h I' false F₁)
    (qL : S₀.f = MvPowerSeries.map ι q₀) (qR : S₁.f = MvPowerSeries.map ι q₁)
    (vl : S₀.FullValid P₀.source) (vv : S₁.FullValid R.source)
    (same : P₀.base = R.base) (whole : Minimal g R.base)
    (u₀ : Sigma F₀) (u₁ : Sigma F₁) (v₀ : HomLabel H e e) (v₁ : HomLabel H t t)
    (strictL : Strict u₀ v₀ P₀.arrow) (strictR : Strict u₁ v₁ R.arrow)
    (left : P₀.base = R.base → Minimal g R.base → S₀.f = MvPowerSeries.map ι q₀ →
      S₀.FullValid P₀.source → P₀.Valid g (susp F₀) → Strict u₀ v₀ P₀.arrow →
      Singularity.Realizes S M (ρ e))
    (right : Minimal g R.base → S₁.f = MvPowerSeries.map ι q₁ →
      S₁.FullValid R.source →
      CoalChain (susp F₁) (g ∘ (Subtype.val : HomLabel H t t → A)) R.source R.target R.arrow →
      (∀ n, LevelQuasi (susp F₁) (g ∘ (Subtype.val : HomLabel H t t → A)) R.arrow R.target n) →
      Strict u₁ v₁ R.arrow →
      Singularity.Realizes T M (ρ t))
    (X₂ X₃ : M.Obj)
    (l₂ : OrderedCells M (ρ e) (((L.active 2).sort (· ≤ ·)).map (ρ ∘ L.atSlot 2)) X₂)
    (l₃ : OrderedCells M (ρ t) (((L.active 3).sort (· ≤ ·)).map (ρ ∘ L.atSlot 3)) X₃)
    (r₂ : RetractAt M (ρ t) X₂ R.base (R.cells.twist 0) (R.cells.twist 2)
      R.cells.inT R.cells.outT R.cells.homT R.cells.t)
    (r₃ : RetractAt M (ρ e) X₃ R.base (R.cells.twist 1) (R.cells.twist 3)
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
  have n₁ : ((E.restored f q₁ hq₁).change ι).potential ≠ 0 := by
    rw [Split.changed_potential,E.restored_potential]
    intro e
    apply nz₁
    rw [← hq₁,show q₁ = 0 from series_injective ι (e.trans (map_zero _).symm),map_zero]
  let W := D.individual_transport E f ι q₀ q₁ hq₀ hq₁
    S T e₀ e₁ U V M ρ R P₀ L forgetShift g vr vp S₀ S₁ qL qR vl vv same whole
    u₀ u₁ v₀ v₁ strictL strictR left right X₂ X₃ l₂ l₃ r₂ r₃ n₀ n₁
  exact D.contact_via_transported E f ι q₀ q₁ hq₀ hq₁ W nz₀ nz₁ sq G μ scalar cf P' ex al cmp cos dr dr' ch nul

#print axioms individual_contact

end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
