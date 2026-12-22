import HigherReconstruction.DiagonalSection31DROriginalNativeEvenTaylorFlatWitness31
import HigherReconstruction.DiagonalSelectedOriginalFixedOddComponentReflection21
import HigherReconstruction.OddRoofPolyContact

/-! The printed even path only uses reflection on components of the
original completed Taylor arrow. Moving an arc back through the source
coordinate presentation uses the inverse of completedMC at degrees zero
and one, not an inverse of Taylor. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex

open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open DR.Simplicial

private abbrev completionArcSketch31 (X : SetData) : DR.Sketch := ⟨X.obj 0, X.Arc⟩

private theorem reflectCompletedComponents31 {S T : DR.Sketch} {X Y X' Y' : SetData}
    (a : Model S X) (b : Model T Y) (E : ∀ n, X.obj n ≃ X'.obj n)
    (hE : ∀ {n m} (u : Delta n m) (x : X.obj m), X'.pull u (E m x) = E n (X.pull u x))
    (F : Map Y Y') (f : Map X' Y') (g : S.V → T.V)
    (hg : ∀ x, F.app 0 (b.pts (g x)) = f.app 0 (E 0 (a.pts x)))
    (inj : Function.Injective (nativeMCComponentsMap21 f))
    {x y : S.V} (path : T.Linked (g x) (g y)) : S.Linked x y := by
  let u (s : S.V) : X'.obj 0 := E 0 (a.pts s)
  let v (s : T.V) : Y'.obj 0 := F.app 0 (b.pts s)
  have cf : DR.Sketch.Covers (X:=T) (Y:=completionArcSketch31 Y') v :=
    fun s t e => F.arc (b.lines s t e)
  have hv : Quotient.mk (nativeMCComponentSetoid21 Y') (v (g x)) =
      Quotient.mk (nativeMCComponentSetoid21 Y') (v (g y)) :=
    Quotient.sound (DR.Sketch.carry cf path)
  have hit : nativeMCComponentsMap21 f (Quotient.mk _ (u x)) =
      nativeMCComponentsMap21 f (Quotient.mk _ (u y)) := by
    change Quotient.mk (nativeMCComponentSetoid21 Y') (f.app 0 (u x)) =
      Quotient.mk (nativeMCComponentSetoid21 Y') (f.app 0 (u y))
    exact (congrArg (Quotient.mk (nativeMCComponentSetoid21 Y')) (hg x).symm).trans
      (hv.trans (congrArg (Quotient.mk (nativeMCComponentSetoid21 Y')) (hg y)))
  let back (z : X'.obj 0) : S.V := a.pts.symm ((E 0).symm z)
  have cb : DR.Sketch.Covers (X:=completionArcSketch31 X') (Y:=S) back := by
    intro s t e
    change X'.Arc s t at e
    let z : X.obj 1 := (E 1).symm e.val
    have row (i : Fin 2) (q : X'.obj 0) (hq : X'.pull (vertex i) e.val = q) :
        X.pull (vertex i) z = (E 0).symm q := by
      apply (E 0).injective
      exact ((hE (vertex i) z).symm.trans
        (congrArg (X'.pull (vertex i)) ((E 1).apply_symm_apply e.val))).trans
        (hq.trans ((E 0).apply_symm_apply q).symm)
    have w : X.Arc (a.pts (back s)) (a.pts (back t)) :=
      ⟨z, (row 1 s e.property.1).trans (a.pts.apply_symm_apply ((E 0).symm s)).symm,
        (row 0 t e.property.2).trans (a.pts.apply_symm_apply ((E 0).symm t)).symm⟩
    exact (a.lines (back s) (back t)).symm w
  have hu : (completionArcSketch31 X').Linked (u x) (u y) := Quotient.exact (inj hit)
  have back_u (s : S.V) : back (u s) = s := by
    change a.pts.symm ((E 0).symm (E 0 (a.pts s))) = s
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have h := DR.Sketch.carry cb hu
  rwa [back_u x, back_u y] at h

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
  {P : Palette k I} {W : ℕ}

theorem nativeEvenTaylorFlat_connected_of_pi031 (o : Weight.Labels I) (T : Series P W)
    (hs : Swap T) (hc : Core T o)
    (inj : Function.Injective (nativeMCComponentsMap21 (nativeTaylorFlatMap31 o T hs hc)))
    (x y : Left o W k)
    (path : Joined P .even (W:ℤ) (DR.push T hs hc x).val (DR.push T hs hc y).val) :
    Weight.Connected o W x.val y.val := by
  let A := polyOps k o W
  let B := hochOps P W
  let X : SetData := polyMC k o W
  let Y : SetData := hochMC P W
  let X' : SetData := A.flatMCSet31
  let Y' : SetData := B.flatMCSet31
  let E (n : ℕ) : X.obj n ≃ X'.obj n := A.completedMC n
  let F (n : ℕ) : Y.obj n ≃ Y'.obj n := B.completedMC n
  let a : Model (DR.weighted k o W) X := nativePolyMCModel31 o W
  let b : Model (DR.arrays P .even (W:ℤ)) Y :=
    DR.Simplicial.hochschild (X:=Y) (nativeHochEvenPointEquiv31 P W)
      (nativeHochEvenOmegaOneEquiv31 P W)
  let f : Map X Y := mcMap o T hs hc
  let f' : Map X' Y' := nativeTaylorFlatMap31 o T hs hc
  have hv (u : Left o W k) :
      (B.flatMCCompare31).app 0 (b.pts (DR.push T hs hc u)) = f'.app 0 (E 0 (a.pts u)) := by
    let j : X.obj 0 := nativePolyPointEquiv31 o W u
    let v : Y.obj 0 := nativeHochEvenPointEquiv31 P W (DR.push T hs hc u)
    have hj : f.app 0 j = v := nativeMcMapPoint_eq31 o T hs hc u
    have he : (E 0).symm (E 0 j) = j := (E 0).symm_apply_apply j
    change F 0 v = F 0 (f.app 0 ((E 0).symm (E 0 j)))
    exact congrArg (F 0) (hj.symm.trans (congrArg (f.app 0) he.symm))
  have q : (DR.arrays P .even (W:ℤ)).Linked (DR.push T hs hc x) (DR.push T hs hc y) :=
    (DR.arrays_iff (DR.push T hs hc x) (DR.push T hs hc y)).mp path
  have r : (DR.weighted k o W).Linked x y :=
    reflectCompletedComponents31 a b E (fun u z => (A.flatMCCompare31).natural u z)
      (B.flatMCCompare31) f' (DR.push T hs hc) hv inj q
  exact PolyComparison.connected (a:=x) (b:=y) ((DR.weighted_iff x y).mpr r)

#print axioms nativeEvenTaylorFlat_connected_of_pi031
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex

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

theorem printedCFActualEvenPathContactFromComponentReflection31 (A : Star.Analytic K k)
    (o : Labels I) (P : Palette k I) {W : ℕ} (hW : 1 < W) (h3 : 3 < W)
    (L : Unary.Strict (Unary.evenWeights k I) (Unary.evenWeights k J))
    (hs : Swap ((Cubic.selected A o P).flow hW))
    (hc : Core ((Cubic.selected A o P).flow hW) o)
    (inj : Function.Injective
      (nativeMCComponentsMap21 (nativeTaylorFlatMap31 o ((Cubic.selected A o P).flow hW) hs hc)))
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
