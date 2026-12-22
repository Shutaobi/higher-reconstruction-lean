import HigherReconstruction.DiagonalSelectedLiteralRoofContact
import HigherReconstruction.SelectedNativeSplitJets
import HigherReconstruction.PeifferContactEquiv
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
  [CharZero k] [CharZero h] [CharZero l]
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

/-! Acceptance invocation of the existing signed pointed-roof terminal on
the very same equations and their native quotient jets. -/
theorem original_native_acceptance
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
    (left : P₀.base = R.base → Objectwise H g unit R.base → v₀.val = unit e → S₀.f = MvPowerSeries.map ι q₀ →
      S₀.FullValid P₀.source → StrictMinimal (susp F₀) u₀ P₀.source → UnitRows u₀ S₀.out → P₀.Valid g (susp F₀) → Strict u₀ v₀ P₀.arrow →
      Singularity.PointedRoof S M (ρ e))
    (right : Objectwise H g unit R.base → v₁.val = unit t → S₁.f = MvPowerSeries.map ι q₁ →
      S₁.FullValid R.source → StrictMinimal (susp F₁) u₁ R.source → UnitRows u₁ S₁.out →
      CoalChain (susp F₁) (g ∘ (Subtype.val : HomLabel H t t → A)) R.source R.target R.arrow →
      (∀ n, LevelQuasi (susp F₁) (g ∘ (Subtype.val : HomLabel H t t → A)) R.arrow R.target n) →
      Strict u₁ v₁ R.arrow →
      Singularity.PointedRoof T M (ρ t))
    {BA BB : Type} (Z : Rectifier h BA BB)
    (X₂ X₃ : M.Obj)
    (l₂ : OrderedCells M (ρ e) (((L.active 2).sort (· ≤ ·)).map (ρ ∘ L.atSlot 2)) X₂)
    (l₃ : OrderedCells M (ρ t) (((L.active 3).sort (· ≤ ·)).map (ρ ∘ L.atSlot 3)) X₃)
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
      D.o.isSome = E.o.isSome ∧ Contact D.h E.h ∧
      Nonempty (Hyp D.h ≃ₐ[k] Hyp E.h) ∧
      (HHPrimitive.Block.RootCondition k → Fintype.card J = Fintype.card J' →
        Nonempty (Hyp D.potential ≃ₐ[k] Hyp E.potential)) ∧
      (letI : Algebra k₀ h := ι.toAlgebra
       Function.Bijective (fun x : R₀ => D.restoredJets (K:=h) f q₀ hq₀ (e₀ x)) ∧
       Function.Bijective (fun x : R₁ => E.restoredJets (K:=h) f q₁ hq₁ (e₁ x))) := by
  obtain ⟨n,par,c⟩ := D.literal_roof_contact E f ι q₀ q₁ hq₀ hq₁
    S T e₀ e₁ U V M ρ hc R P₀ L forgetShift g vr vp S₀ S₁ qL qR vl vv same unit whole
    u₀ u₁ v₀ v₁ atE atT strictL strictR srcL srcR unitL unitR left right
    Z X₂ X₃ l₂ l₃ r₂ r₃ nz₀ nz₁ sq G μ scalar cf P' ex al cmp cos dr dr' ch nul
  refine ⟨n,par,c,c.quotient,fun roots pairs => (D.extend_contact E roots par c pairs).quotient,?_⟩
  letI : Algebra k₀ h := ι.toAlgebra
  exact ⟨(D.restoredJets_bijective (K:=h) f q₀ hq₀).comp e₀.bijective,
    (E.restoredJets_bijective (K:=h) f q₁ hq₁).comp e₁.bijective⟩

#print axioms original_native_acceptance
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
