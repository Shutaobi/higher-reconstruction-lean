import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryInputReplacements31

/-! The original constant four-word row with its three mergers. After
subtracting t times the four positive pure-shear values, its four
negative replacements are the actual native input differentials. -/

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

def originalPrismQuaternaryInputRow31
    (ad : Adapted T b) (F : DiagonalBar.Prism.Family k (Index k T))
    (i j l m s : Bool) (a₀ c₀ e₀ h₀ da dc de dh : MatrixBar.L k T) : MatrixBar.L k T :=
  let D := source ad
  let Pa := parityX (MatrixBar.g (k := k) (T := T)) a₀
  let Pc := parityX (MatrixBar.g (k := k) (T := T)) c₀
  let Pe := parityX (MatrixBar.g (k := k) (T := T)) e₀
  show MatrixBar.L k T from
    -DiagonalBar.Prism.ev F s [(da, m), (c₀, l), (e₀, j), (h₀, i)] +
      DiagonalBar.Prism.ev F s [(D.mul Pa c₀, l), (e₀, j), (h₀, i)] -
      DiagonalBar.Prism.ev F s [(Pa, m), (dc, l), (e₀, j), (h₀, i)] +
      DiagonalBar.Prism.ev F s [(Pa, m), (D.mul Pc e₀, j), (h₀, i)] -
      DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (de, j), (h₀, i)] +
      DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (D.mul Pe h₀, i)] -
      DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (Pe, j), (dh, i)]

theorem originalPrismNativeQuaternaryConstant_subShears31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ q₄ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m s : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time m t) (time s t)).X q₁)
    (c : ((deform ad hx hw).reduced (time l t) (time m t)).X q₂)
    (e : ((deform ad hx hw).reduced (time j t) (time l t)).X q₃)
    (h : ((deform ad hx hw).reduced (time i t) (time j t)).X q₄) :
    let M := deform ad hx hw
    let W := twistOdd ad hx hw
    let F := z.co r
    let a₀ := MatrixBar.encode a
    let c₀ := MatrixBar.encode c
    let e₀ := MatrixBar.encode e
    let h₀ := MatrixBar.encode h
    let Pa := parityX (MatrixBar.g (k := k) (T := T)) a₀
    let Pc := parityX (MatrixBar.g (k := k) (T := T)) c₀
    let Pe := parityX (MatrixBar.g (k := k) (T := T)) e₀
    let da := (M.reduced (time m t) (time s t)).d q₁ a
    let dc := (M.reduced (time l t) (time m t)).d q₂ c
    let de := (M.reduced (time j t) (time l t)).d q₃ e
    let dh := (M.reduced (time i t) (time j t)).d q₄ h
    let w : DiagonalBar.Prism.Path k (Index k T) := [(a₀, m), (c₀, l), (e₀, j), (h₀, i)]
    let E1 := DiagonalBar.Prism.ev F s [(W.shear s m a₀, m), (c₀, l), (e₀, j), (h₀, i)]
    let E2 := DiagonalBar.Prism.ev F s [(Pa, m), (W.shear m l c₀, l), (e₀, j), (h₀, i)]
    let E3 := DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (W.shear l j e₀, j), (h₀, i)]
    let E4 := DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (Pe, j), (W.shear j i h₀, i)]
    DiagonalBar.Prism.inside W false s (DiagonalBar.Prism.ev F s) w -
        t • (E1 + E2 + E3 + E4) =
      originalPrismQuaternaryInputRow31 ad F i j l m s a₀ c₀ e₀ h₀
      (MatrixBar.encode da) (MatrixBar.encode dc) (MatrixBar.encode de) (MatrixBar.encode dh) := by
  intro M W F a₀ c₀ e₀ h₀ Pa Pc Pe da dc de dh w E1 E2 E3 E4
  let D := source ad
  have hI0 : DiagonalBar.Prism.inside W false s (DiagonalBar.Prism.ev F s) w =
      -DiagonalBar.Prism.ev F s [(D.d a₀, m), (c₀, l), (e₀, j), (h₀, i)] +
        DiagonalBar.Prism.ev F s [(D.mul Pa c₀, l), (e₀, j), (h₀, i)] -
        DiagonalBar.Prism.ev F s [(Pa, m), (D.d c₀, l), (e₀, j), (h₀, i)] +
        DiagonalBar.Prism.ev F s [(Pa, m), (D.mul Pc e₀, j), (h₀, i)] -
        DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (D.d e₀, j), (h₀, i)] +
        DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (D.mul Pe h₀, i)] -
        DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (Pe, j), (D.d h₀, i)] := by
    change DiagonalBar.Prism.inside W false s (DiagonalBar.Prism.ev F s) [(a₀, m), (c₀, l), (e₀, j), (h₀, i)] = _
    simp [DiagonalBar.Prism.inside, D, Pa, Pc, Pe, sub_eq_add_neg, add_assoc]
  have hInputs :
      (DiagonalBar.Prism.ev F s [(MatrixBar.encode da, m), (c₀, l), (e₀, j), (h₀, i)] =
        DiagonalBar.Prism.ev F s [(D.d a₀, m), (c₀, l), (e₀, j), (h₀, i)] + t • E1) ∧
      (DiagonalBar.Prism.ev F s [(Pa, m), (MatrixBar.encode dc, l), (e₀, j), (h₀, i)] =
        DiagonalBar.Prism.ev F s [(Pa, m), (D.d c₀, l), (e₀, j), (h₀, i)] + t • E2) ∧
      (DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (MatrixBar.encode de, j), (h₀, i)] =
        DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (D.d e₀, j), (h₀, i)] + t • E3) ∧
      (DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (Pe, j), (MatrixBar.encode dh, i)] =
        DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (Pe, j), (D.d h₀, i)] + t • E4) :=
    originalPrismNativeQuaternaryInputReplacements_encode31 ad hx hw p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hInputs
  change _ =
    -DiagonalBar.Prism.ev F s [(MatrixBar.encode da, m), (c₀, l), (e₀, j), (h₀, i)] +
      DiagonalBar.Prism.ev F s [(D.mul Pa c₀, l), (e₀, j), (h₀, i)] -
      DiagonalBar.Prism.ev F s [(Pa, m), (MatrixBar.encode dc, l), (e₀, j), (h₀, i)] +
      DiagonalBar.Prism.ev F s [(Pa, m), (D.mul Pc e₀, j), (h₀, i)] -
      DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (MatrixBar.encode de, j), (h₀, i)] +
      DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (D.mul Pe h₀, i)] -
      DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (Pe, j), (MatrixBar.encode dh, i)]
  rw [hI0, h₁, h₂, h₃, h₄]
  simp only [smul_add]
  abel

#print axioms originalPrismQuaternaryInputRow31
#print axioms originalPrismNativeQuaternaryConstant_subShears31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
