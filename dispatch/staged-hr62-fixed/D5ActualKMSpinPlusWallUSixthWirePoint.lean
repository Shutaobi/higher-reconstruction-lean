import D5ActualKMSpinPlusWallUWireCoefficients
import D5ActualKMSpinPlusWallWirePoint
import D5ActualOriginalWireSurfacePostcomposeThin

/-! The original sixth leg contracts to the very same original Wire
point, preserving all actual marked coordinates and the quotient map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual Polynomial HROriginalWireBase HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusWallOriginalUSixthWirePoint :
    (actualKMSpinPlusWallOriginalUSixthRead K).comp (originalSixthSurfaceScalar K) =
      (actualKMSpinPlusWallUConstantMap K).comp (actualKMSpinPlusWallWirePointRead K) := by
  let B := ActualKMSpinPlusWallBase K
  let Q := ActualKMSpinPlusWallUSixthOpen K
  let g : Polynomial B →+* Q := algebraMap _ _
  let u := actualKMSpinPlusWallURawWireRead K
  let v := actualKMSpinPlusWallVRawWireRead K
  have huv (a : FirstUProduct K) (b : B)
      (hu : u a = actualKMSpinPlusWallUConstantMap K b) (hv : v a = C b) : u a = (g.comp v) a :=
    hu.trans (congrArg (fun z => g z) hv).symm
  have hv : (g.comp v) (firstUProdF K) = 0 :=
    (congrArg (fun z => g z) (actualKMSpinPlusWallVRawWireRead_kills K)).trans (map_zero g)
  have hcomp : readSurface K u (actualKMSpinPlusWallURawWireRead_kills K) = readSurface K (g.comp v) hv :=
    readSurface_eq_of_original_coordinates K u (g.comp v) (actualKMSpinPlusWallURawWireRead_kills K) hv
      (fun a => huv _ _ (actualKMSpinPlusWallURawWireRead_K K a) (actualKMSpinPlusWallVRawWireRead_K K a))
      (huv _ _ (actualKMSpinPlusWallURawWireRead_X K) (actualKMSpinPlusWallVRawWireRead_X K))
      (huv _ _ (actualKMSpinPlusWallURawWireRead_Y K) (actualKMSpinPlusWallVRawWireRead_Y K))
      (huv _ _ (actualKMSpinPlusWallURawWireRead_Z K) (actualKMSpinPlusWallVRawWireRead_Z K))
      (fun j => huv _ _ (actualKMSpinPlusWallURawWireRead_root K j) (actualKMSpinPlusWallVRawWireRead_root K j))
  calc
    _ = readSurface K u (actualKMSpinPlusWallURawWireRead_kills K) :=
      (actualKMSpinPlusWallURawToOriginalWire K).symm
    _ = readSurface K (g.comp v) hv := hcomp
    _ = g.comp (readSurface K v (actualKMSpinPlusWallVRawWireRead_kills K)) :=
      actualWireReadSurface_comp_of_eq K v g (g.comp v) (actualKMSpinPlusWallVRawWireRead_kills K) hv rfl
    _ = g.comp (Polynomial.C.comp (actualKMSpinPlusWallWirePointRead K)) :=
      congrArg (fun z : HROriginalWireBase.Surface K →+* Polynomial B => g.comp z)
        ((actualKMSpinPlusWallVRawToOriginalWire K).trans (actualKMSpinPlusWallOriginalVPivotWirePoint K))
    _ = _ := rfl

#print axioms actualKMSpinPlusWallOriginalUSixthWirePoint
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
