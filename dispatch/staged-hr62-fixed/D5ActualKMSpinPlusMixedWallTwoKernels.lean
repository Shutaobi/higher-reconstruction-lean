import D5ActualKMSpinPlusMixedWallUGenerator
import D5ActualKMSpinPlusMixedWallFromV2
import D5ActualKMSpinPlusWallV2PlaneAxisKernel

/-! The two actual chart kernels restrict to one ideal in the same
pre-curve mixed wall, not just to zeros at a chosen point. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusMixedWall_chartKernels_agree :
    Ideal.map (actualKMSpinPlusMixedWallFromU K)
        (RingHom.ker (actualKMSpinPlusWallULocalizedAxis K)) =
      Ideal.map (actualKMSpinPlusMixedWallFromV2 K)
        (RingHom.ker (actualKMSpinPlusWallV2PlaneAxis K)) := by
  let f := actualKMSpinPlusMixedWallRead K
  let z := f (exactOldVDenseU_Z K)
  let v := f (exactOldVDenseU_U K)
  let b := f (actualKMSpinPlusAmbientRoot K 3)
  let q := f (actualKMSpinPlusWallMixedV2OriginalRing K (qAt K 2))
  obtain ⟨_,_,hUnit,hz,_⟩ := actualKMSpinPlusMixedAmbient_conormal K f
    (actualKMSpinPlusMixedWallRead_eq_zero K)
  have hZ : z+b^2 = (v^2-b^2)*(q-1) := hz.trans (mul_comm _ _)
  calc
    _ = Ideal.span ({z+b^2} : Set (ActualKMSpinPlusMixedWallAmbient K)) := by
      rw [actualKMSpinPlusWallULocalizedAxis_ker, Ideal.map_span, Set.image_singleton,
        actualKMSpinPlusMixedWallFromU_reads_generator]
    _ = Ideal.span {q-1} := by
      rw [hZ]
      exact Ideal.span_singleton_mul_left_unit hUnit (q-1)
    _ = _ := by
      rw [actualKMSpinPlusWallV2PlaneAxis_ker, Ideal.map_span, Set.image_singleton,
        actualKMSpinPlusMixedWallFromV2_reads_generator]

#print axioms actualKMSpinPlusMixedWall_chartKernels_agree
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
