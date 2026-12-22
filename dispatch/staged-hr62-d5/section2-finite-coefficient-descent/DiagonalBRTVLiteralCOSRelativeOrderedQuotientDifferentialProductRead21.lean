import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedQuotientDifferential21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedQuotientReadBackProduct21

/-! At an original composable pair of coefficient representatives,
read the derivative of their quotient product on the literal
product of the raw representatives. The previously checked
ordinary product read and same μ zero preservation perform this
change of representative; no Leibniz or d-square is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem relativeCOSOrderedQuotientDifferential_product_mk_muRead21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (i j r : Slot.{0}) (n p : ℤ)
    (a : relativeOrderedPositiveWordSupport21 S K i j n)
    (b : relativeOrderedPositiveWordSupport21 S K j r p) :
    relativeCOSOrderedQuotientDifferential21 S st i r (n+p)
        (relativeCOSOrderedQuotientMul21 S K i j r n p
          ((relativeCOSOrderedKernelSpan21 S K i j n).mkQ a)
          ((relativeCOSOrderedKernelSpan21 S K j r p).mkQ b)) =
      relativeCOSOrderedRawDetector_quotLift21 S K i r (n+p+1)
        (relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m)
          (((rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)).symm a.val) *
            ((rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)).symm b.val)))) := by
  let e := rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)
  let w := relativeOrderedPositiveWordMul21 S K i j r n p a b
  let q₁ := (relativeCOSOrderedKernelSpan21 S K i j n).mkQ a
  let q₂ := (relativeCOSOrderedKernelSpan21 S K j r p).mkQ b
  let q := (relativeCOSOrderedKernelSpan21 S K i r (n+p)).mkQ w
  let x := e.symm w.val
  let y := e.symm a.val * e.symm b.val
  let μ := relativeNormalBlockMk21 S K
  let L := relativeProjectedRawDLinear21 S K m
  have hr (u v : Slot.{0}) (s : ℤ) (a₀ : relativeOrderedPositiveWordSupport21 S K u v s) :
      (relativeCOSOrderedQuotientReadBack21 S K u v s
        ((relativeCOSOrderedKernelSpan21 S K u v s).mkQ a₀)).val = μ (e.symm a₀.val) := by
    rw [relativeCOSOrderedQuotientReadBack_mk21 S K u v s a₀]
    exact relativeOrderedPositiveWordCoeff_raw21 S K u v s a₀
  have hm : relativeCOSOrderedQuotientMul21 S K i j r n p q₁ q₂ = q :=
    relativeCOSOrderedQuotientMul_mk_mk21 S K i j r n p a b
  have hprod := relativeCOSOrderedQuotientReadBack_mul21 S K i j r n p q₁ q₂
  rw [hm] at hprod
  have ha : (relativeCOSOrderedQuotientReadBack21 S K i j n q₁).val = μ (e.symm a.val) := hr i j n a
  have hb : (relativeCOSOrderedQuotientReadBack21 S K j r p q₂).val = μ (e.symm b.val) := hr j r p b
  have hμ : μ x = μ y := by
    calc
      _ = (relativeCOSOrderedQuotientReadBack21 S K i r (n+p) q).val := (hr i r (n+p) w).symm
      _ = _ := hprod
      _ = _ := by
        change _ = μ (e.symm a.val * e.symm b.val)
        rw [ha, hb, map_mul]
  have hzero : μ (x-y) = 0 := by rw [map_sub, hμ, sub_self]
  have hD : L (x-y) = 0 := relativeProjectedRawD_muZero21 S st (x-y) hzero
  have he : L x = L y := sub_eq_zero.mp ((map_sub L x y).symm.trans hD)
  calc
    _ = relativeCOSOrderedQuotientDifferential21 S st i r (n+p) q :=
      congrArg (relativeCOSOrderedQuotientDifferential21 S st i r (n+p)) hm
    _ = relativeCOSOrderedRawDetector_quotLift21 S K i r (n+p+1) (L x) :=
      relativeCOSOrderedQuotientDifferential_mk_muRead21 S st i r (n+p) w
    _ = _ := congrArg (relativeCOSOrderedRawDetector_quotLift21 S K i r (n+p+1)) he

#print axioms relativeCOSOrderedQuotientDifferential_product_mk_muRead21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
