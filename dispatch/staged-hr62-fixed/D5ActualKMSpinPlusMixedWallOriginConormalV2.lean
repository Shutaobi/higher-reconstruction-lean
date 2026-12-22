import D5ActualKMSpinPlusMixedWallAndOriginAmbient
import D5ActualKMSpinPlusMixedAmbientConormalClass

/-! Apply the actual mixed-chart frame change on the literal scalar
wall and then on its Cartan origin cut. This uses the pre-curve
rings, where the generator q₂-1 has not yet been killed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusMixedWall_conormal :
    let f := actualKMSpinPlusMixedWallRead K
    let v := f (exactOldVDenseU_U K)
    let z := f (exactOldVDenseU_Z K)
    let b := f (actualKMSpinPlusAmbientRoot K 3)
    let q := f (actualKMSpinPlusWallMixedV2OriginalRing K (qAt K 2))
    let H := f (exactOldUBaseToVDenseU K (oldUH K))
    ∃ j : ActualKMSpinPlusMixedWallAmbient K, j*H = 1 ∧
      actualWallPrincipalIdeal (j*(z+b^2)) = actualWallPrincipalIdeal (q-1) ∧
      ∃ hm : j*(z+b^2) ∈ actualWallPrincipalIdeal (q-1),
        (Submodule.Quotient.mk ⟨j*(z+b^2),hm⟩ : ActualWallPrincipalConormal (q-1)) =
          v^2 • Submodule.Quotient.mk (actualWallPrincipalGenerator (q-1)) :=
  actualKMSpinPlusMixedAmbient_conormal_class K (actualKMSpinPlusMixedWallRead K)
    (actualKMSpinPlusMixedWallRead_eq_zero K)

theorem actualKMSpinPlusMixedOrigin_conormal :
    let f := actualKMSpinPlusMixedOriginRead K
    let v := f (exactOldVDenseU_U K)
    let z := f (exactOldVDenseU_Z K)
    let q := f (actualKMSpinPlusWallMixedV2OriginalRing K (qAt K 2))
    let H := f (exactOldUBaseToVDenseU K (oldUH K))
    ∃ j : ActualKMSpinPlusMixedOriginAmbient K, j*H = 1 ∧
      actualWallPrincipalIdeal (j*z) = actualWallPrincipalIdeal (q-1) ∧
      ∃ hm : j*z ∈ actualWallPrincipalIdeal (q-1),
        (Submodule.Quotient.mk ⟨j*z,hm⟩ : ActualWallPrincipalConormal (q-1)) =
          v^2 • Submodule.Quotient.mk (actualWallPrincipalGenerator (q-1)) := by
  let f := actualKMSpinPlusMixedOriginRead K
  let v := f (exactOldVDenseU_U K)
  let z := f (exactOldVDenseU_Z K)
  let q := f (actualKMSpinPlusWallMixedV2OriginalRing K (qAt K 2))
  let H := f (exactOldUBaseToVDenseU K (oldUH K))
  have hb : f (actualKMSpinPlusAmbientRoot K 3) = 0 :=
    actualKMSpinPlusMixedOriginRead_root K 3
  have hWall : f (actualKMSpinPlusAmbientRoot K 3) + f (actualKMSpinPlusAmbientRoot K 4) = 0 :=
    (congrArg₂ (·+·) hb (actualKMSpinPlusMixedOriginRead_root K 4)).trans (zero_add 0)
  obtain ⟨j,hj,hv,hz,hr⟩ := actualKMSpinPlusMixedAmbient_conormal K f hWall
  have hUnitJ : IsUnit j := isUnit_iff_exists_inv.mpr ⟨H,hj⟩
  have hZeroSq : (0 : ActualKMSpinPlusMixedOriginAmbient K)^(2 : ℕ) = 0 :=
    (pow_two (0 : ActualKMSpinPlusMixedOriginAmbient K)).trans (zero_mul _)
  have hUnitV : IsUnit (v^2) :=
    by simpa only [hb,hZeroSq,sub_zero] using hv
  have hZ : z = (q-1)*v^2 :=
    by simpa only [hb,hZeroSq,sub_zero,add_zero] using hz
  have hR : j*z - v^2*(q-1) = (q-1)^2*(-j*v^2) :=
    by simpa only [hb,hZeroSq,sub_zero,add_zero] using hr
  have hMul : j*z = (j*v^2)*(q-1) := by rw [hZ]; ring
  have hI : actualWallPrincipalIdeal (j*z) = actualWallPrincipalIdeal (q-1) := by
    rw [hMul]
    exact Ideal.span_singleton_mul_left_unit (hUnitJ.mul hUnitV) (q-1)
  have hm : j*z ∈ actualWallPrincipalIdeal (q-1) :=
    hI ▸ (Ideal.mem_span_singleton_self _)
  refine ⟨j,hj,hI,hm,?_⟩
  apply actualWallPrincipalConormal_class_change (q-1) ⟨j*z,hm⟩ (v^2) (-j*v^2)
  calc
    _ = (q-1)^2*(-j*v^2) := hR
    _ = (-j*v^2)*(q-1)^2 := by ring

#print axioms actualKMSpinPlusMixedWall_conormal
#print axioms actualKMSpinPlusMixedOrigin_conormal
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
