import HigherReconstruction.DiagonalSection31CFActualOddCompletedTaylorDR22Input31
import HigherReconstruction.DiagonalSection31CFActualOriginalOddStarSamePoint31
import HigherReconstruction.OddRoofDRSelected

/-! The exact DR-vertex formula on the actual normalized scalar and
selected graph, with the literal quantum vertex and component relation
rather than an auxiliary comparison between abstract MC classes. -/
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

theorem printedCFActualOddCompletedTaylorStar_on_scalar31 (A : Star.Analytic K k)
    (o : Labels I) (P : Palette k I) {W : ℕ} (hW : 1 < W) (h3 : 3 < W)
    (hA5 : Stokes.Configuration.Unsuspend.PropositionA5 A o P)
    (f : MvPowerSeries I k) (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    let x := Weight.source f
    let hx := (Weight.point_iff o x).mp (Weight.source_point o h3 hf)
    (Grid.printedCFFixedCompletedTaylorData31 A o P hW hA5).star x hx.1 =
      oddPoint P (((Cubic.selected A o P).geometry.family P).actual f) := by
  intro x hx
  exact printedCFOriginalOddStarSamePoint31 A o P hW h3 f hf

theorem printedCFActualOddSelectedComponentsFromDR22_31 (A : Star.Analytic K k)
    (o : Labels I) (P : Palette k I) {W : ℕ} (hW : 1 < W) (h3 : 3 < W)
    (hA5 : Stokes.Configuration.Unsuspend.PropositionA5 A o P)
    (dr : Grid.DR22ActualOddInput31 P o W) {f g : MvPowerSeries I k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    Joined P .odd (W:ℤ)
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual f))
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual g)) ↔
    Weight.Connected o W (Weight.source f) (Weight.source g) := by
  let T := Grid.printedCFFixedCompletedTaylorData31 A o P hW hA5
  let x : Left o W k := ⟨Weight.source f,Weight.source_point o h3 hf⟩
  let y : Left o W k := ⟨Weight.source g,Weight.source_point o h3 hg⟩
  obtain ⟨E,hE⟩ := Grid.FixedCompletedTaylorData31.oddComponents P o W T dr
  obtain ⟨hx,ex⟩ := hE x
  obtain ⟨hy,ey⟩ := hE y
  have xf : T.star x.val ((Weight.point_iff o x.val).mp x.property).1 =
      oddPoint P (((Cubic.selected A o P).geometry.family P).actual f) :=
    printedCFActualOddCompletedTaylorStar_on_scalar31 A o P hW h3 hA5 f hf
  have yg : T.star y.val ((Weight.point_iff o y.val).mp y.property).1 =
      oddPoint P (((Cubic.selected A o P).geometry.family P).actual g) :=
    printedCFActualOddCompletedTaylorStar_on_scalar31 A o P hW h3 hA5 g hg
  constructor
  · intro h
    have hQ : E (Quotient.mk _ x) = E (Quotient.mk _ y) := by
      rw [ex,ey]
      apply Quotient.sound
      change Relation.EqvGen (Edge P .odd (W:ℤ))
         (T.star x.val ((Weight.point_iff o x.val).mp x.property).1)
         (T.star y.val ((Weight.point_iff o y.val).mp y.property).1)
      rw [xf,yg]
      exact h.2.2
    exact connected (a:=x) (b:=y) (Quotient.exact (E.injective hQ))
  · intro h
    have hS : Quotient.mk (sourceEq o W k) x = Quotient.mk _ y := (Stage.Shift.component_iff x y).mpr h
    have hQ := congrArg E hS
    rw [ex,ey] at hQ
    have hJ := Quotient.exact hQ
    change Relation.EqvGen (Edge P .odd (W:ℤ))
       (T.star x.val ((Weight.point_iff o x.val).mp x.property).1)
       (T.star y.val ((Weight.point_iff o y.val).mp y.property).1) at hJ
    rw [xf] at hx
    rw [yg] at hy
    rw [xf,yg] at hJ
    exact ⟨hx,hy,hJ⟩

#print axioms printedCFActualOddCompletedTaylorStar_on_scalar31
#print axioms printedCFActualOddSelectedComponentsFromDR22_31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
