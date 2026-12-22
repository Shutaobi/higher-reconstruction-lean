import HigherReconstruction.HHBarCharPrismOriginalSingletonNativeInputEncodeD31
import HigherReconstruction.HHBarCharPairCycle

/-! All four actual native d_t input slots on the fixed original
four-word. Each read is the original constant d replacement plus t
times that same slot's pure shear. All surviving prefixes are kept. -/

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

theorem originalPrismNativeQuaternaryInputReplacements_encode31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ q₄ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m s : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time m t) (time s t)).X q₁)
    (c : ((deform ad hx hw).reduced (time l t) (time m t)).X q₂)
    (e : ((deform ad hx hw).reduced (time j t) (time l t)).X q₃)
    (h : ((deform ad hx hw).reduced (time i t) (time j t)).X q₄) :
    let M := deform ad hx hw
    let W := twistOdd ad hx hw
    let D := source ad
    let F := z.co r
    let a₀ := MatrixBar.encode a
    let c₀ := MatrixBar.encode c
    let e₀ := MatrixBar.encode e
    let h₀ := MatrixBar.encode h
    let Pa := parityX (MatrixBar.g (k := k) (T := T)) a₀
    let Pc := parityX (MatrixBar.g (k := k) (T := T)) c₀
    let Pe := parityX (MatrixBar.g (k := k) (T := T)) e₀
    let da := MatrixBar.encode ((M.reduced (time m t) (time s t)).d q₁ a)
    let dc := MatrixBar.encode ((M.reduced (time l t) (time m t)).d q₂ c)
    let de := MatrixBar.encode ((M.reduced (time j t) (time l t)).d q₃ e)
    let dh := MatrixBar.encode ((M.reduced (time i t) (time j t)).d q₄ h)
    (DiagonalBar.Prism.ev F s [(da, m), (c₀, l), (e₀, j), (h₀, i)] =
        DiagonalBar.Prism.ev F s [(D.d a₀, m), (c₀, l), (e₀, j), (h₀, i)] +
          t • DiagonalBar.Prism.ev F s [(W.shear s m a₀, m), (c₀, l), (e₀, j), (h₀, i)]) ∧
    (DiagonalBar.Prism.ev F s [(Pa, m), (dc, l), (e₀, j), (h₀, i)] =
        DiagonalBar.Prism.ev F s [(Pa, m), (D.d c₀, l), (e₀, j), (h₀, i)] +
          t • DiagonalBar.Prism.ev F s [(Pa, m), (W.shear m l c₀, l), (e₀, j), (h₀, i)]) ∧
    (DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (de, j), (h₀, i)] =
        DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (D.d e₀, j), (h₀, i)] +
          t • DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (W.shear l j e₀, j), (h₀, i)]) ∧
    (DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (Pe, j), (dh, i)] =
        DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (Pe, j), (D.d h₀, i)] +
          t • DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (Pe, j), (W.shear j i h₀, i)]) := by
  intro M W D F a₀ c₀ e₀ h₀ Pa Pc Pe da dc de dh
  have hd1 : da = D.d a₀ + t • W.shear s m a₀ :=
    originalPrismSingletonNativeInput_encodeD31 ad hx hw q₁ m s t a
  have hd2 : dc = D.d c₀ + t • W.shear m l c₀ :=
    originalPrismSingletonNativeInput_encodeD31 ad hx hw q₂ l m t c
  have hd3 : de = D.d e₀ + t • W.shear l j e₀ :=
    originalPrismSingletonNativeInput_encodeD31 ad hx hw q₃ j l t e
  have hd4 : dh = D.d h₀ + t • W.shear j i h₀ :=
    originalPrismSingletonNativeInput_encodeD31 ad hx hw q₄ i j t h
  have hEv (a' c' e' h' : MatrixBar.L k T) :
      DiagonalBar.Prism.ev F s [(a', m), (c', l), (e', j), (h', i)] =
        (F s [m, l, j, i]) (BarTriangular.letter a' *
          (BarTriangular.letter c' * (BarTriangular.letter e' * BarTriangular.letter h'))) := by
    change (F s [m, l, j, i]) (BarTriangular.letter a' * (BarTriangular.letter c' *
      (BarTriangular.letter e' * (BarTriangular.letter h' * (1 : DiagonalBar.V k (Index k T)))))) = _
    rw [mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd1]
    simp only [hEv, map_add, map_smul, add_mul, smul_mul_assoc]
  · rw [hd2]
    simp only [hEv, map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  · rw [hd3]
    simp only [hEv, map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  · rw [hd4]
    simp only [hEv, map_add, map_smul, mul_add, mul_smul_comm]

#print axioms originalPrismNativeQuaternaryInputReplacements_encode31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
