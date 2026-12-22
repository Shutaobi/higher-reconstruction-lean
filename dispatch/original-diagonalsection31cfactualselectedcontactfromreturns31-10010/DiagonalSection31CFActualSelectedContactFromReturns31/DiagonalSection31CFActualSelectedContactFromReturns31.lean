import HigherReconstruction.DiagonalSection31CFActualOddCompletedTaylorGraphVertex31
import HigherReconstruction.DiagonalSection31CFActualFixedTaylorVertexMC31
import HigherReconstruction.DiagonalSection31CFActualEvenCompletedStarComparison31
import HigherReconstruction.OddRoofDRRecognition
import HigherReconstruction.OddRoofPolyContact

/-! The original even and odd graph paths imply contact from the two
selected forward arrows with returns. For the odd case, the strict
fixed-to-even leg only transports the given path forward by the original
restriction; its inverse, a component quotient equivalence in either
direction, and any nonlinear odd DR theorem are unnecessary. -/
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
open Stage.Shift
open Stokes.Configuration Stokes.Configuration.Unsuspend

universe z
variable {K : Type z} {k I J : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {P : Palette k I} {W : ℕ}

private theorem selectedTaylorReflectPath31 (o : Labels I) (T : Series P W)
    (hs : Swap T) (hc : Core T o)
    (r : DR.Sketch.Return (X:=DR.weighted k o W) (Y:=DR.arrays P .even (W:ℤ)) (DR.push T hs hc))
    (x y : Left o W k)
    (e : Joined P .even (W:ℤ) (DR.push T hs hc x).val (DR.push T hs hc y).val) :
    Weight.Connected o W x.val y.val :=
  PolyComparison.connected (a:=x) (b:=y)
    ((DR.weighted_iff x y).mpr
      (r.reflect ((DR.arrays_iff (DR.push T hs hc x) (DR.push T hs hc y)).mp e)))

theorem printedCFActualEvenPathContactFromReturn31 (A : Star.Analytic K k)
    (o : Labels I) (P : Palette k I) {W : ℕ} (hW : 1 < W) (h3 : 3 < W)
    (L : Unary.Strict (Unary.evenWeights k I) (Unary.evenWeights k J))
    (hs : Swap ((Cubic.selected A o P).flow hW))
    (hc : Core ((Cubic.selected A o P).flow hW) o)
    (r : DR.Sketch.Return (X:=DR.weighted k o W) (Y:=DR.arrays P .even (W:ℤ))
      (DR.push ((Cubic.selected A o P).flow hW) hs hc))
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
    (selectedTaylorReflectPath31 o T hs hc r x y p)

theorem printedCFActualOddPathContactFromReturns31 (A : Star.Analytic K k)
    (o : Labels I) (P : Palette k I) {W : ℕ} (hW : 1 < W) (h3 : 3 < W)
    (L : Unary.Strict (Unary.evenWeights k I) (Unary.evenWeights k J))
    (hA5 : Unsuspend.PropositionA5 A o P)
    (hs : Swap ((Cubic.selected A o P).flow hW))
    (hc : Core ((Cubic.selected A o P).flow hW) o)
    (r : DR.Sketch.Return (X:=DR.weighted k o W) (Y:=DR.arrays P .even (W:ℤ))
      (DR.push ((Cubic.selected A o P).flow hW) hs hc))
    (rOdd : DR.Sketch.Return (X:=DR.arrays P .fixed (W:ℤ)) (Y:=DR.arrays P .odd (W:ℤ))
      (DR.straight (inclusion_DR P (W:ℤ))))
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
  have q : Joined P .fixed (W:ℤ) (X x).val (X y).val :=
    (DR.arrays_iff (X x) (X y)).mpr
      (rOdd.reflect ((DR.arrays_iff (DR.straight D (X x)) (DR.straight D (X y))).mp p))
  have e : Joined P .even (W:ℤ) (HigherReconstruction.OddRoof.Taylor.restrict P (X x).val)
      (HigherReconstruction.OddRoof.Taylor.restrict P (X y).val) :=
    HigherReconstruction.OddRoof.Taylor.Prism.map_joined P (literal_DR P (W:ℤ)) q
  have read (u : Left o W k) :
      HigherReconstruction.OddRoof.Taylor.restrict P (X u).val = (DR.push S hs hc u).val :=
    printedCFActualEvenCompletedStarComparison31 A o P hW hA5 u.val
      ((Weight.point_iff o u.val).mp u.property).1
  rw [read x, read y] at e
  exact HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.manuscript_contact L (o:=o) (W:=W) hW
    (selectedTaylorReflectPath31 o S hs hc r x y e)

#print axioms printedCFActualEvenPathContactFromReturn31
#print axioms printedCFActualOddPathContactFromReturns31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
end
