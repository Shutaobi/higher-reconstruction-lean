import HigherReconstruction.DiagonalSelectedComplexCall
import HigherReconstruction.DiagonalSelectedFullContact
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.Bridge Moser.AffineZariski
open PointRecovery.Morita BRTV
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

/-- The restored split record uses precisely the original axes labels
and the residual restriction of the transported full equation. -/
def restored (f : k₀ →+* k) (q : P k₀ I) (hq : MvPowerSeries.map f q = D.potential) :
    Split k₀ I J where
  y := D.y
  w := D.w
  o := D.o
  coord := D.coord
  h := shrinkP k₀ (axes D.y D.w D.o) q
  order := by
    apply (adic_iff f 3 _).mp
    rw [shrink_change,hq]
    simpa only [splitF_read] using D.order

omit [CharZero k] in
theorem restored_potential (f : k₀ →+* k) (q : P k₀ I) (hq : MvPowerSeries.map f q = D.potential) :
    (D.restored f q hq).potential = q := by
  apply series_injective f
  rw [← (D.restored f q hq).changed_potential,hq]
  change splitF D.y D.w D.o (MvPowerSeries.map f (shrinkP k₀ (axes D.y D.w D.o) q)) = _
  rw [shrink_change,hq,splitF_read]

variable (f : k₀ →+* k) (ι : k₀ →+* h) (q₀ : P k₀ I) (q₁ : P k₀ I')
    (hq₀ : MvPowerSeries.map f q₀ = D.potential)
    (hq₁ : MvPowerSeries.map f q₁ = E.potential)

variable {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁]
  [_root_.Algebra h R₀] [_root_.Algebra h R₁] [IsLocalRing R₀] [IsLocalRing R₁]

/-- The remaining enhanced comparison must be on the *computed* complex full
equations. The residue charts are those of their normalized splits and
the morphism is on the corresponding supported perfect categories. It
cannot be replaced by a comparison of some unrelated chosen models. -/
structure TransportedMorita where
  e₀ : R₀ ≃ₐ[h] Hyp ((D.restored f q₀ hq₀).change ι).potential
  e₁ : R₁ ≃ₐ[h] Hyp ((E.restored f q₁ hq₁).change ι).potential
  left : Singularity h R₀
  right : Singularity h R₁
  comparisonL : Singularity.Comparison ((D.restored f q₀ hq₀).change ι) e₀ left
  comparisonR : Singularity.Comparison ((E.restored f q₁ hq₁).change ι) e₁ right
  route : OnPerfect left.supported right.supported

omit [CharZero k] in
/-- Apply the named §2 marked-model/Keller inputs to the transported
actual full models, use normalized real CF once, and descend contact
from those exact computed complex residual series. -/
theorem contact_via_transported (U : TransportedMorita (R₀:=R₀) (R₁:=R₁) D E f ι q₀ q₁ hq₀ hq₁)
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
  have r := ((D.restored f q₀ hq₀).change ι).recover_signed ((E.restored f q₁ hq₁).change ι) sq n₀ n₁ U.comparisonL U.comparisonR G U.route
  have c := ((D.restored f q₀ hq₀).change ι).normalized.from_ordered_complex ((E.restored f q₁ hq₁).change ι).normalized μ scalar cf P' ex al cmp cos dr dr' r
  have full : Contact ((D.restored f q₀ hq₀).change ι).h ((E.restored f q₁ hq₁).change ι).h := ((D.restored f q₀ hq₀).change ι).residual_contact.trans (c.trans ((E.restored f q₁ hq₁).change ι).residual_contact.symm)
  exact ⟨r.1,r.2.1,D.contact_of_full_descent E f ι q₀ q₁ hq₀ hq₁ r.1 ch nul full⟩

#print axioms restored_potential
#print axioms contact_via_transported
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
