import D5ActualKMSpinPlusMixedWallFromU
import D5ActualKMSpinPlusWallULocalizedAxisKernel
import D5ActualKMSpinPlusMixedAmbientUnits

/-! Read the actual U-side axis generator on the shared pre-curve
mixed wall: it is z+b₃², with all variables from the original arrows. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusMixedWallFromU_reads_Z :
    actualKMSpinPlusMixedWallFromU K
      (algebraMap (ActualKMSpinPlusWallUPlane K) (ActualKMSpinPlusWallUAmbientOpen K)
        (MvPolynomial.X true)) =
      actualKMSpinPlusMixedWallRead K (exactOldVDenseU_Z K) := by
  let m : ActualKMSpinPlusWallUPlane K →+* ActualKMSpinPlusWallUAmbientOpen K := algebraMap _ _
  have h : actualKMSpinPlusWallUOriginalToAmbient K (oldUBaseToPu K (oldUZ K)) =
      m (MvPolynomial.X true) :=
    (actualKMSpinPlusWallUOriginalToAmbient_read K (oldUZ K)).trans
      (congrArg m (actualKMSpinPlusWallUPlaneRead_Z K))
  exact (congrArg (actualKMSpinPlusMixedWallFromU K) h.symm).trans
    ((actualKMSpinPlusMixedWallFromU_reads_oldBase K (oldUZ K)).trans
      (congrArg (actualKMSpinPlusMixedWallRead K) (exactOldUBaseToVDenseU_Z K)))

theorem actualKMSpinPlusMixedWallFromU_reads_generator :
    actualKMSpinPlusMixedWallFromU K (actualKMSpinPlusWallUAxisGenerator K) =
      actualKMSpinPlusMixedWallRead K (exactOldVDenseU_Z K) +
        (actualKMSpinPlusMixedWallRead K (actualKMSpinPlusAmbientRoot K 3))^2 := by
  let m : ActualKMSpinPlusWallUPlane K →+* ActualKMSpinPlusWallUAmbientOpen K := algebraMap _ _
  let F := actualKMSpinPlusMixedWallFromU K
  let q := actualKMSpinPlusMixedWallRead K
  let b := actualKMSpinPlusWallRead K (MvPolynomial.X (3 : Fin 5))
  have hb : actualKMSpinPlusMixedWallFromBase K b = q (actualKMSpinPlusAmbientRoot K 3) :=
    (actualKMSpinPlusMixedWallFromBase_read K (MvPolynomial.X (3 : Fin 5))).trans
      (congrArg q (actualKMSpinPlusMixedAmbientCartan_X K 3))
  have hC : F (m (MvPolynomial.C (b^2))) = (q (actualKMSpinPlusAmbientRoot K 3))^2 :=
    (actualKMSpinPlusMixedWallFromU_reads_base K (b^2)).trans
      ((map_pow (actualKMSpinPlusMixedWallFromBase K) b 2).trans
        (congrArg (fun x : ActualKMSpinPlusMixedWallAmbient K => x^2) hb))
  calc
    _ = F (m (MvPolynomial.X true + MvPolynomial.C (b^2))) :=
      congrArg F (actualKMSpinPlusWallUAxisGenerator_read K)
    _ = F (m (MvPolynomial.X true)) + F (m (MvPolynomial.C (b^2))) := by simp only [map_add]
    _ = _ := congrArg₂ (·+·) (actualKMSpinPlusMixedWallFromU_reads_Z K) hC

#print axioms actualKMSpinPlusMixedWallFromU_reads_Z
#print axioms actualKMSpinPlusMixedWallFromU_reads_generator
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
