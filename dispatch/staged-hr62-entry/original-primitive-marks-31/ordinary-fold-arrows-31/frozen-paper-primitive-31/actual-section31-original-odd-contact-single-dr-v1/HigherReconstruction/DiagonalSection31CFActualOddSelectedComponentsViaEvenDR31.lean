import HigherReconstruction.DiagonalSection31CFActualOddSelectedClassesViaEvenDR31
import HigherReconstruction.DiagonalSection31CFActualOddCompletedTaylorGraphVertex31

/-! Read the actual selected odd component equivalence at its original
two cubic graph vertices, not at an arbitrarily reselected point. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open Stokes.Configuration Stokes.Configuration.Unsuspend
universe z
variable {K : Type z} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]

theorem printedCFActualOddSelectedComponentsViaEvenDR31 (A : Star.Analytic K k)
    (o : Labels I) (P : Palette k I) {W : ℕ} (hW : 1 < W) (h3 : 3 < W)
    (hA5 : Unsuspend.PropositionA5 A o P) (dr : Stage.Shift.DR.Simplicial.Equivalences k I)
    {f g : MvPowerSeries I k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    Joined P .odd (W:ℤ)
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual f))
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual g)) ↔
    Weight.Connected o W (Weight.source f) (Weight.source g) := by
  let T := Grid.printedCFFixedCompletedTaylorData31 A o P hW hA5
  let x : Left o W k := ⟨Weight.source f,Weight.source_point o h3 hf⟩
  let y : Left o W k := ⟨Weight.source g,Weight.source_point o h3 hg⟩
  let a : Grid.OddTaylorRight31 P W :=
    ⟨T.star x.val ((Weight.point_iff o x.val).mp x.property).1,T.oddStarMC31 x⟩
  let b : Grid.OddTaylorRight31 P W :=
    ⟨T.star y.val ((Weight.point_iff o y.val).mp y.property).1,T.oddStarMC31 y⟩
  obtain ⟨E,e⟩ := printedCFActualOddSelectedClassesViaEvenDR31 A o P hW hA5 dr
  have ax : a.val = oddPoint P (((Cubic.selected A o P).geometry.family P).actual f) :=
    printedCFActualOddCompletedTaylorStar_on_scalar31 A o P hW h3 hA5 f hf
  have by' : b.val = oddPoint P (((Cubic.selected A o P).geometry.family P).actual g) :=
    printedCFActualOddCompletedTaylorStar_on_scalar31 A o P hW h3 hA5 g hg
  have hQ : Joined P .odd (W:ℤ) a.val b.val ↔
      Quotient.mk (Grid.oddTaylorTargetEq31 P W) a = Quotient.mk _ b :=
    ⟨fun h => Quotient.sound h.2.2,fun h => ⟨a.property,b.property,Quotient.exact h⟩⟩
  rw [ax,by'] at hQ
  refine hQ.trans ?_
  have r : Quotient.mk (Grid.oddTaylorTargetEq31 P W) a = Quotient.mk _ b ↔
      Quotient.mk (sourceEq o W k) x = Quotient.mk _ y := by
    change Quotient.mk (Grid.oddTaylorTargetEq31 P W) a = Quotient.mk _ b ↔ _
    rw [← show E (Quotient.mk _ x) = Quotient.mk _ a from e x,
      ← show E (Quotient.mk _ y) = Quotient.mk _ b from e y,E.injective.eq_iff]
  exact r.trans (Stage.Shift.component_iff x y)

#print axioms printedCFActualOddSelectedComponentsViaEvenDR31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
