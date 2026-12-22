import HigherReconstruction.HHBarCharPrismOriginalSingletonNativeInputEncodeD31
import HigherReconstruction.HHBarCharPairCycle

/-! Actual d_t encoding in each of the three ordered positions of the
fixed original ternary word. The two sites with surviving parity carry
precisely those original prefixes. The three evaluations are positive
reads; the bar face itself subtracts each one. -/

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

theorem originalPrismNativeTernaryInputReplacements_encode31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let M := deform ad hx hw
    let W := twistOdd ad hx hw
    let D := source ad
    let F := z.co r
    let a₀ := MatrixBar.encode a
    let c₀ := MatrixBar.encode c
    let e₀ := MatrixBar.encode e
    let Pa := parityX (MatrixBar.g (k := k) (T := T)) a₀
    let Pc := parityX (MatrixBar.g (k := k) (T := T)) c₀
    let da := MatrixBar.encode ((M.reduced (time l t) (time m t)).d q₁ a)
    let dc := MatrixBar.encode ((M.reduced (time j t) (time l t)).d q₂ c)
    let de := MatrixBar.encode ((M.reduced (time i t) (time j t)).d q₃ e)
    (DiagonalBar.Prism.ev F m [(da, l), (c₀, j), (e₀, i)] =
        DiagonalBar.Prism.ev F m [(D.d a₀, l), (c₀, j), (e₀, i)] +
          t • DiagonalBar.Prism.ev F m [(W.shear m l a₀, l), (c₀, j), (e₀, i)]) ∧
    (DiagonalBar.Prism.ev F m [(Pa, l), (dc, j), (e₀, i)] =
        DiagonalBar.Prism.ev F m [(Pa, l), (D.d c₀, j), (e₀, i)] +
          t • DiagonalBar.Prism.ev F m [(Pa, l), (W.shear l j c₀, j), (e₀, i)]) ∧
    (DiagonalBar.Prism.ev F m [(Pa, l), (Pc, j), (de, i)] =
        DiagonalBar.Prism.ev F m [(Pa, l), (Pc, j), (D.d e₀, i)] +
          t • DiagonalBar.Prism.ev F m [(Pa, l), (Pc, j), (W.shear j i e₀, i)]) := by
  intro M W D F a₀ c₀ e₀ Pa Pc da dc de
  have hDa : da = D.d a₀ + t • W.shear m l a₀ :=
    originalPrismSingletonNativeInput_encodeD31 ad hx hw q₁ l m t a
  have hDc : dc = D.d c₀ + t • W.shear l j c₀ :=
    originalPrismSingletonNativeInput_encodeD31 ad hx hw q₂ j l t c
  have hDe : de = D.d e₀ + t • W.shear j i e₀ :=
    originalPrismSingletonNativeInput_encodeD31 ad hx hw q₃ i j t e
  have hEv (u v w : MatrixBar.L k T) :
      DiagonalBar.Prism.ev F m [(u, l), (v, j), (w, i)] =
        (F m [l, j, i]) (BarTriangular.letter u * (BarTriangular.letter v * BarTriangular.letter w)) := by
    change (F m [l, j, i]) (BarTriangular.letter u * (BarTriangular.letter v *
      (BarTriangular.letter w * (1 : DiagonalBar.V k (Index k T))))) = _
    rw [mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hDa]
    simp only [hEv, map_add, map_smul, add_mul, smul_mul_assoc]
  · rw [hDc]
    simp only [hEv, map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  · rw [hDe]
    simp only [hEv, map_add, map_smul, mul_add, mul_smul_comm]

#print axioms originalPrismNativeTernaryInputReplacements_encode31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
