import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetectorQuotLift21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedReadBackSpan21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedPositiveWordCoefficient21

/-! The actual signed raw derivative followed by the same fixed
ordered word filter, before defining any differential on μ's
quotient. The relation-span reduction uses only the precise
zero-preservation test on the original μ and its checked detector
read. No differential on a typed corner is presupposed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

def relativeCOSOrderedCoefficientDifferential21 (m : Ops K S.labels.Label)
    (i j : Slot.{0}) (n : ℤ) :
    relativeOrderedPositiveWordSupport21 S K i j n →ₗ[K]
      relativeOrderedPositiveWordSupport21 S K i j (n+1) :=
  let e := rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)
  (relativeCOSOrderedWordFilter21 S K i j (n+1)).comp
    (e.toLinearMap.comp
      ((rawCobDifferential21 (relativeRawOps21 S m)).comp
        (e.symm.toLinearEquiv.toLinearMap.comp
          (relativeOrderedPositiveWordSupport21 S K i j n).subtype)))

theorem relativeCOSOrderedCoefficientDifferential_mkQ21 (m : Ops K S.labels.Label)
    (i j : Slot.{0}) (n : ℤ) (v : relativeOrderedPositiveWordSupport21 S K i j n) :
    (relativeCOSOrderedKernelSpan21 S K i j (n+1)).mkQ
        (relativeCOSOrderedCoefficientDifferential21 S m i j n v) =
      relativeCOSOrderedRawDetector21 S K i j (n+1)
        (rawCobDifferential21 (relativeRawOps21 S m)
          ((rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)).symm v.val)) :=
  rfl

theorem relativeCOSOrderedKernelSpan_rawMuZero21 (i j : Slot.{0}) (n : ℤ)
    {v : relativeOrderedPositiveWordSupport21 S K i j n}
    (hv : v ∈ relativeCOSOrderedKernelSpan21 S K i j n) :
    relativeNormalBlockMk21 S K ((rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)).symm v.val) = 0 := by
  have h := LinearMap.mem_ker.mp (relativeCOSOrderedReadBack_span_le_ker21 S K i j n hv)
  have hval : relativeOrderedPositiveWordCoeff21 S K i j n v = 0 :=
    congrArg (fun z : ↥(relativeProjectedCorner21 S K i j ⊓ relativeNormalIntegralImage21 S K n) => z.val) h
  exact (relativeOrderedPositiveWordCoeff_raw21 S K i j n v).symm.trans hval

theorem relativeCOSOrderedCoefficientDifferential_memSpan_ofMuDZero21 (m : Ops K S.labels.Label)
    (i j : Slot.{0}) (n : ℤ) (v : relativeOrderedPositiveWordSupport21 S K i j n)
    (hv : relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m)
      ((rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)).symm v.val)) = 0) :
    relativeCOSOrderedCoefficientDifferential21 S m i j n v ∈
      relativeCOSOrderedKernelSpan21 S K i j (n+1) := by
  let x := rawCobDifferential21 (relativeRawOps21 S m)
    ((rawCobWordCoordinates21 K (relativeRawDegreeIndex21 S)).symm v.val)
  have hu := relativeCOSOrderedRawDetector_quotLift_mk21 S K i j (n+1)
    (0 : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S))
  simp only [map_zero] at hu
  have hz : (relativeCOSOrderedKernelSpan21 S K i j (n+1)).mkQ
      (relativeCOSOrderedCoefficientDifferential21 S m i j n v) = 0 := by
    calc
      _ = relativeCOSOrderedRawDetector21 S K i j (n+1) x :=
        relativeCOSOrderedCoefficientDifferential_mkQ21 S m i j n v
      _ = relativeCOSOrderedRawDetector_quotLift21 S K i j (n+1) (relativeNormalBlockMk21 S K x) :=
        (relativeCOSOrderedRawDetector_quotLift_mk21 S K i j (n+1) x).symm
      _ = 0 := (congrArg (relativeCOSOrderedRawDetector_quotLift21 S K i j (n+1)) hv).trans hu
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz

theorem relativeCOSOrderedCoefficientDifferential_span_comap21 (m : Ops K S.labels.Label)
    (i j : Slot.{0}) (n : ℤ)
    (hzero : ∀ x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S),
      relativeNormalBlockMk21 S K x = 0 →
        relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m) x) = 0) :
    relativeCOSOrderedKernelSpan21 S K i j n ≤
      (relativeCOSOrderedKernelSpan21 S K i j (n+1)).comap
        (relativeCOSOrderedCoefficientDifferential21 S m i j n) := by
  intro v hv
  exact relativeCOSOrderedCoefficientDifferential_memSpan_ofMuDZero21 S m i j n v
    (hzero _ (relativeCOSOrderedKernelSpan_rawMuZero21 S i j n hv))

#print axioms relativeCOSOrderedCoefficientDifferential21
#print axioms relativeCOSOrderedCoefficientDifferential_mkQ21
#print axioms relativeCOSOrderedKernelSpan_rawMuZero21
#print axioms relativeCOSOrderedCoefficientDifferential_memSpan_ofMuDZero21
#print axioms relativeCOSOrderedCoefficientDifferential_span_comap21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
