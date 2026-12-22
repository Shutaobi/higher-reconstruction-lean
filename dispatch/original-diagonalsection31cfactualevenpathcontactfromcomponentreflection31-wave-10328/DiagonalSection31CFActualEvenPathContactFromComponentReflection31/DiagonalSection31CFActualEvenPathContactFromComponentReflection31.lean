import HigherReconstruction.DiagonalSection31DROriginalNativeEvenTaylorComponentReflection31

/-! The literal even chart contact conclusion with only π₀ reflection of
its original Taylor map. The geometric hypotheses and original chart
endpoints are unchanged. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion

open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open Stage.Shift Stage.Shift.Homogeneous.Simplex
open Stokes.Configuration

universe z
variable {K : Type z} {k I J : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {P : Palette k I} {W : ℕ}

theorem printedCFActualEvenPathContactFromComponentReflection31 (A : Star.Analytic K k)
    (o : Labels I) (P : Palette k I) {W : ℕ} (hW : 1 < W) (h3 : 3 < W)
    (L : Unary.Strict (Unary.evenWeights k I) (Unary.evenWeights k J))
    (hs : Swap ((Cubic.selected A o P).flow hW))
    (hc : Core ((Cubic.selected A o P).flow hW) o)
    (inj : NativeEvenTaylorPi0Reflects31 o ((Cubic.selected A o P).flow hW) hs hc)
    {f : MvPowerSeries I k} {g : MvPowerSeries J k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (path : Joined P .even (W:ℤ)
      (evenPoint P (((Cubic.selected A o P).geometry.family P).actual f))
      (evenPoint P (((Cubic.selected A o P).geometry.family P).actual (HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.normalized L g)))) :
    Polar.Contact f g := by
  let C := Cubic.selected A o P
  let T := C.flow hW
  let x : Left o W k := ⟨Weight.source f,Weight.source_point o h3 hf⟩
  let y : Left o W k := ⟨Weight.source (HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.normalized L g),
    Weight.source_point o h3 (normalized_order L hg)⟩
  have hx : (DR.push T hs hc x).val = evenPoint P ((C.geometry.family P).actual f) :=
    C.vertex hW hf h3
  have hy : (DR.push T hs hc y).val = evenPoint P ((C.geometry.family P).actual (HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.normalized L g)) :=
    C.vertex hW (normalized_order L hg) h3
  have p : Joined P .even (W:ℤ) (DR.push T hs hc x).val (DR.push T hs hc y).val := by
    rw [hx, hy]
    exact path
  exact HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.manuscript_contact L (o:=o) (W:=W) hW
    (nativeEvenTaylorFlat_connected_of_pi031 o T hs hc inj x y p)

#print axioms printedCFActualEvenPathContactFromComponentReflection31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
end
