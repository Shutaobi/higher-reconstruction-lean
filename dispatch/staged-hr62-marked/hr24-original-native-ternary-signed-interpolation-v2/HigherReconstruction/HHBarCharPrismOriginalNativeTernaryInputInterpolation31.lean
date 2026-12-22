import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryCocycleSummand31
import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryInputReplacements31

/-! On one fixed original native ternary word, combine I0+t I1 into
the three native input differential slots with the existing two merges.
The endpoint phases, output differential and lag are not moved here. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

def originalPrismTernaryInputDifferentialRow31
    (ad : Adapted T b) (F : DiagonalBar.Prism.Family k (Index k T))
    (i j l m : Bool) (a₀ c₀ e₀ da dc de : MatrixBar.L k T) : MatrixBar.L k T :=
  let D := source ad
  let Pa := parityX (MatrixBar.g (k := k) (T := T)) a₀
  let Pc := parityX (MatrixBar.g (k := k) (T := T)) c₀
  show MatrixBar.L k T from
    -DiagonalBar.Prism.ev F m [(da, l), (c₀, j), (e₀, i)] +
      DiagonalBar.Prism.ev F m [(D.mul Pa c₀, j), (e₀, i)] -
      DiagonalBar.Prism.ev F m [(Pa, l), (dc, j), (e₀, i)] +
      DiagonalBar.Prism.ev F m [(Pa, l), (D.mul Pc e₀, i)] -
      DiagonalBar.Prism.ev F m [(Pa, l), (Pc, j), (de, i)]

theorem originalPrismNativeTernaryInside_inputDifferential31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let M := deform ad hx hw
    let W := twistOdd ad hx hw
    let _D := source ad
    let F := z.co r
    let a₀ := MatrixBar.encode a
    let c₀ := MatrixBar.encode c
    let e₀ := MatrixBar.encode e
    let da := MatrixBar.encode ((M.reduced (time l t) (time m t)).d q₁ a)
    let dc := MatrixBar.encode ((M.reduced (time j t) (time l t)).d q₂ c)
    let de := MatrixBar.encode ((M.reduced (time i t) (time j t)).d q₃ e)
    let w : DiagonalBar.Prism.Path k (Index k T) := [(a₀, l), (c₀, j), (e₀, i)]
    DiagonalBar.Prism.inside W false m (DiagonalBar.Prism.ev F m) w +
        t • DiagonalBar.Prism.inside W true m (DiagonalBar.Prism.ev F m) w =
      originalPrismTernaryInputDifferentialRow31 ad F i j l m a₀ c₀ e₀ da dc de := by
  intro M W D F a₀ c₀ e₀ da dc de w
  let Pa := parityX (MatrixBar.g (k := k) (T := T)) a₀
  let Pc := parityX (MatrixBar.g (k := k) (T := T)) c₀
  have hI₀ : DiagonalBar.Prism.inside W false m (DiagonalBar.Prism.ev F m) w =
      -DiagonalBar.Prism.ev F m [(D.d a₀, l), (c₀, j), (e₀, i)] +
        DiagonalBar.Prism.ev F m [(D.mul Pa c₀, j), (e₀, i)] -
        DiagonalBar.Prism.ev F m [(Pa, l), (D.d c₀, j), (e₀, i)] +
        DiagonalBar.Prism.ev F m [(Pa, l), (D.mul Pc e₀, i)] -
        DiagonalBar.Prism.ev F m [(Pa, l), (Pc, j), (D.d e₀, i)] :=
    originalPrismTernaryInside_constant31 ad W F i j l m a₀ c₀ e₀
  have hI₁ : DiagonalBar.Prism.inside W true m (DiagonalBar.Prism.ev F m) w =
      -DiagonalBar.Prism.ev F m [(W.shear m l a₀, l), (c₀, j), (e₀, i)] -
        DiagonalBar.Prism.ev F m [(Pa, l), (W.shear l j c₀, j), (e₀, i)] -
        DiagonalBar.Prism.ev F m [(Pa, l), (Pc, j), (W.shear j i e₀, i)] := by
    change DiagonalBar.Prism.inside W true m (DiagonalBar.Prism.ev F m) [(a₀, l), (c₀, j), (e₀, i)] = _
    simp [DiagonalBar.Prism.inside, Pa, Pc, sub_eq_add_neg, add_assoc]
  have hReplace :
      (DiagonalBar.Prism.ev F m [(da, l), (c₀, j), (e₀, i)] =
        DiagonalBar.Prism.ev F m [(D.d a₀, l), (c₀, j), (e₀, i)] + t • DiagonalBar.Prism.ev F m [(W.shear m l a₀, l), (c₀, j), (e₀, i)]) ∧
      (DiagonalBar.Prism.ev F m [(Pa, l), (dc, j), (e₀, i)] =
        DiagonalBar.Prism.ev F m [(Pa, l), (D.d c₀, j), (e₀, i)] + t • DiagonalBar.Prism.ev F m [(Pa, l), (W.shear l j c₀, j), (e₀, i)]) ∧
      (DiagonalBar.Prism.ev F m [(Pa, l), (Pc, j), (de, i)] =
        DiagonalBar.Prism.ev F m [(Pa, l), (Pc, j), (D.d e₀, i)] + t • DiagonalBar.Prism.ev F m [(Pa, l), (Pc, j), (W.shear j i e₀, i)]) :=
    originalPrismNativeTernaryInputReplacements_encode31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e
  obtain ⟨h₁, h₂, h₃⟩ := hReplace
  change _ =
    -DiagonalBar.Prism.ev F m [(da, l), (c₀, j), (e₀, i)] +
      DiagonalBar.Prism.ev F m [(D.mul Pa c₀, j), (e₀, i)] -
      DiagonalBar.Prism.ev F m [(Pa, l), (dc, j), (e₀, i)] +
      DiagonalBar.Prism.ev F m [(Pa, l), (D.mul Pc e₀, i)] -
      DiagonalBar.Prism.ev F m [(Pa, l), (Pc, j), (de, i)]
  rw [hI₀, hI₁, h₁, h₂, h₃]
  simp only [smul_sub, smul_neg]
  abel

#print axioms originalPrismTernaryInputDifferentialRow31
#print axioms originalPrismNativeTernaryInside_inputDifferential31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
