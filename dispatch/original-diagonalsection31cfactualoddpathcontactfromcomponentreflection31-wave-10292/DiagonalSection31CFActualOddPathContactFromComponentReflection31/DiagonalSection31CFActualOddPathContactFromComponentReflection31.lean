import HigherReconstruction.DiagonalSection31CFActualSelectedContactFromReturns31
import HigherReconstruction.DiagonalSelectedOriginalFixedOddComponentReflection21

/-! At the printed fixed/odd endpoints, the one use of the odd inverse in
the previous proof was reflection of components. Keep the original fixed
Taylor vertices and transport their exact even restrictions forward. The
even Taylor reflection input and original geometry stay unchanged. -/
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
open Stokes.Configuration Stokes.Configuration.Unsuspend

universe z
variable {K : Type z} {k I J : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {P : Palette k I} {W : ℕ}

theorem printedCFActualOddPathContactFromComponentReflection31 (A : Star.Analytic K k)
    (o : Labels I) (P : Palette k I) {W : ℕ} (hW : 1 < W) (h3 : 3 < W)
    (L : Unary.Strict (Unary.evenWeights k I) (Unary.evenWeights k J))
    (hA5 : Unsuspend.PropositionA5 A o P)
    (hs : Swap ((Cubic.selected A o P).flow hW))
    (hc : Core ((Cubic.selected A o P).flow hW) o)
    (r : DR.Sketch.Return (X:=DR.weighted k o W) (Y:=DR.arrays P .even (W:ℤ))
      (DR.push ((Cubic.selected A o P).flow hW) hs hc))
    (injOdd : Function.Injective (nativeMCComponentsMap21 (originalFixedToOddMCMap31 P W)))
    {f : MvPowerSeries I k} {g : MvPowerSeries J k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (path : Joined P .odd (W:ℤ)
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual f))
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual (HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.normalized L g)))) :
    Polar.Contact f g := by
  let C := Cubic.selected A o P
  let S := C.flow hW
  let T := Grid.printedCFFixedCompletedTaylorData31 A o P hW hA5
  let X (u : Left o W k) : DR.Vert P .fixed (W:ℤ) :=
    ⟨T.star u.val ((Weight.point_iff o u.val).mp u.property).1, T.fixedStarMC31 u⟩
  let x : Left o W k := ⟨Weight.source f,Weight.source_point o h3 hf⟩
  let y : Left o W k := ⟨Weight.source (HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.normalized L g),
    Weight.source_point o h3 (normalized_order L hg)⟩
  let D := inclusion_DR P (W:ℤ)
  have hx : (DR.straight D (X x)).val = oddPoint P ((C.geometry.family P).actual f) :=
    printedCFActualOddCompletedTaylorStar_on_scalar31 A o P hW h3 hA5 f hf
  have hy : (DR.straight D (X y)).val = oddPoint P ((C.geometry.family P).actual (HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.normalized L g)) :=
    printedCFActualOddCompletedTaylorStar_on_scalar31 A o P hW h3 hA5 (HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.normalized L g)
      (normalized_order L hg)
  have p : Joined P .odd (W:ℤ) (DR.straight D (X x)).val (DR.straight D (X y)).val := by
    rw [hx, hy]
    exact path
  have p' : Joined P .odd (W:ℤ) (X x).val (X y).val := p
  have e : Joined P .even (W:ℤ) (HigherReconstruction.OddRoof.Taylor.restrict P (X x).val)
      (HigherReconstruction.OddRoof.Taylor.restrict P (X y).val) :=
    original_through_fixed_of_pi021 P W injOdd (X x).property (X y).property p'
  have read (u : Left o W k) :
      HigherReconstruction.OddRoof.Taylor.restrict P (X u).val = (DR.push S hs hc u).val :=
    printedCFActualEvenCompletedStarComparison31 A o P hW hA5 u.val
      ((Weight.point_iff o u.val).mp u.property).1
  rw [(read x).trans (C.vertex hW hf h3),
    (read y).trans (C.vertex hW (normalized_order L hg) h3)] at e
  exact printedCFActualEvenPathContactFromReturn31 A o P hW h3 L hs hc r hf hg e

#print axioms printedCFActualOddPathContactFromComponentReflection31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
end
