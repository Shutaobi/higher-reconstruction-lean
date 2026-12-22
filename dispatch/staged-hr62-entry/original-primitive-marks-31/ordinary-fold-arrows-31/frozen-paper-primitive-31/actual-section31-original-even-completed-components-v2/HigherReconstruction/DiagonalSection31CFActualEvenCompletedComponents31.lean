import HigherReconstruction.HHAngularCFDictionary
import HigherReconstruction.HHAngularCFPointed
import HigherReconstruction.OddRoofDRSelected
import HigherReconstruction.OddRoofVertexQuotient

/-! Dolgushev--Rogers 2.2 on the original completed E₀ Taylor series,
with its exact finite-cut divisor and the exact original graph values.
No new path, auxiliary minimal model, or comparison is assumed. -/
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

theorem printedCFActualEvenCompletedComponents31 (A : Star.Analytic K k)
    (o : Labels I) (P : Palette k I) {W : ℕ} (hW : 1 < W) (h3 : 3 < W)
    (hA5 : Stokes.Configuration.Unsuspend.PropositionA5 A o P)
    (dr : DR22 P o W) {f g : MvPowerSeries I k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    Joined P .even (W:ℤ)
      (evenPoint P (((Cubic.selected A o P).geometry.family P).actual f))
      (evenPoint P (((Cubic.selected A o P).geometry.family P).actual g)) ↔
    Weight.Connected o W (Weight.source f) (Weight.source g) := by
  let C := Cubic.selected A o P
  let T := C.flow hW
  let x : Left o W k := ⟨Weight.source f,Weight.source_point o h3 hf⟩
  let y : Left o W k := ⟨Weight.source g,Weight.source_point o h3 hg⟩
  have dg : T.DG o := Unsuspend.all_dg hA5 hW
  have h := T.joined_iff dr dg (C.quasi hW) x y
  have xf : T.star x.val = evenPoint P ((C.geometry.family P).actual f) := C.vertex hW hf h3
  have yg : T.star y.val = evenPoint P ((C.geometry.family P).actual g) := C.vertex hW hg h3
  rw [xf,yg] at h
  have read : (sourceEq o W k).r x y ↔
      Quotient.mk (sourceEq o W k) x = Quotient.mk (sourceEq o W k) y :=
    ⟨Quotient.sound,Quotient.exact⟩
  exact h.trans (read.trans (Stage.Shift.component_iff x y))

#print axioms printedCFActualEvenCompletedComponents31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
