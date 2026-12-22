import HigherReconstruction.DiagonalSelectedTransportedContact
import HigherReconstruction.DiagonalSection31OriginalOrderedContactFromNamedDR31

/-! The original transported Morita comparison and field descent, using
the named D-R hypotheses on the two literal recovered simplicial maps.
Do not replace the recovered pair or choose a different palette. -/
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

variable (f : k₀ →+* k) (ι : k₀ →+* h) (q₀ : P k₀ I) (q₁ : P k₀ I')
    (hq₀ : MvPowerSeries.map f q₀ = D.potential)
    (hq₁ : MvPowerSeries.map f q₁ = E.potential)

variable {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁]
  [_root_.Algebra h R₀] [_root_.Algebra h R₁] [IsLocalRing R₀] [IsLocalRing R₁]

omit [CharZero k] in
theorem contact_via_transported_from_named_dr21 (U : TransportedMorita (R₀:=R₀) (R₁:=R₁) D E f ι q₀ q₁ hq₀ hq₁)
    (nz₀ : D.potential ≠ 0) (nz₁ : E.potential ≠ 0)
    (sq : D.o.isSome = true ∨ E.o.isSome = true → ∃ a : h, a*a = -1)
    (G : Hoch.Standard.{0,0} h)
    (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels ((D.restored f q₀ hq₀).change ι).residual) (((D.restored f q₀ hq₀).change ι).normalized.ordered l))
    (P' : Palette h ((E.restored f q₁ hq₁).change ι).residual)
    (crossing : Crossing.{0,0} h) (cmp : Uniqueness.{0,0} h) (cos : Graph.COS41.{0,0} h)
    (dTaylor : ((D.restored f q₀ hq₀).change ι).normalized.OriginalSelectedTaylorDR31 μ scalar cf)
    (dOdd : ((D.restored f q₀ hq₀).change ι).normalized.OriginalSelectedOddDR31)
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
  have c := ((D.restored f q₀ hq₀).change ι).normalized.from_ordered_complex_from_named_dr31
    ((E.restored f q₁ hq₁).change ι).normalized μ scalar cf P' crossing cmp cos dTaylor dOdd r
  have full : Contact ((D.restored f q₀ hq₀).change ι).h ((E.restored f q₁ hq₁).change ι).h :=
    ((D.restored f q₀ hq₀).change ι).residual_contact.trans
      (c.2.2.trans ((E.restored f q₁ hq₁).change ι).residual_contact.symm)
  exact ⟨r.1,r.2.1,D.contact_of_full_descent E f ι q₀ q₁ hq₀ hq₁ r.1 ch nul full⟩

#print axioms contact_via_transported_from_named_dr21
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
