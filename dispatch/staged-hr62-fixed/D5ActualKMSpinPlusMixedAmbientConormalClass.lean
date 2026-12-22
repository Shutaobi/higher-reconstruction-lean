import D5ActualKMSpinPlusMixedAmbientConormal
import D5ActualWallPrincipalConormalChange

/-! Read the exact fifth mixed ambient residual as a class in the
single actual ideal (q-1)/(q-1)^2. The scope is before the curve
quotient. No generator regularity is inferred from this identity. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open UniversalResidual
universe u v
variable (K : Type u) [Field K] [CharZero K] {R : Type v} [CommRing R]
  (f : OldVDenseU K →+* R)

theorem actualKMSpinPlusMixedAmbient_conormal_class
    (hWall : f (actualKMSpinPlusAmbientRoot K 3) + f (actualKMSpinPlusAmbientRoot K 4) = 0) :
    let v := f (exactOldVDenseU_U K)
    let z := f (exactOldVDenseU_Z K)
    let b := f (actualKMSpinPlusAmbientRoot K 3)
    let q := f (actualKMSpinPlusWallMixedV2OriginalRing K (qAt K 2))
    let H := f (exactOldUBaseToVDenseU K (oldUH K))
    ∃ Hinv : R, Hinv*H = 1 ∧
      actualWallPrincipalIdeal (Hinv*(z+b^2)) = actualWallPrincipalIdeal (q-1) ∧
      ∃ hm : Hinv*(z+b^2) ∈ actualWallPrincipalIdeal (q-1),
        (Submodule.Quotient.mk ⟨Hinv*(z+b^2),hm⟩ : ActualWallPrincipalConormal (q-1)) =
          v^2 • Submodule.Quotient.mk (actualWallPrincipalGenerator (q-1)) := by
  let v := f (exactOldVDenseU_U K)
  let z := f (exactOldVDenseU_Z K)
  let b := f (actualKMSpinPlusAmbientRoot K 3)
  let q := f (actualKMSpinPlusWallMixedV2OriginalRing K (qAt K 2))
  let H := f (exactOldUBaseToVDenseU K (oldUH K))
  obtain ⟨j,hj,hv,hz,hr⟩ := actualKMSpinPlusMixedAmbient_conormal K f hWall
  have hUnit : IsUnit j := isUnit_iff_exists_inv.mpr ⟨H,hj⟩
  have hMul : j*(z+b^2) = (j*(v^2-b^2))*(q-1) := by
    rw [show z+b^2 = (q-1)*(v^2-b^2) from hz]
    ring
  have hI : actualWallPrincipalIdeal (j*(z+b^2)) = actualWallPrincipalIdeal (q-1) := by
    rw [hMul]
    exact Ideal.span_singleton_mul_left_unit (hUnit.mul hv) (q-1)
  have hm : j*(z+b^2) ∈ actualWallPrincipalIdeal (q-1) :=
    hI ▸ (Ideal.mem_span_singleton_self _)
  refine ⟨j,hj,hI,hm,?_⟩
  apply actualWallPrincipalConormal_class_change (q-1) ⟨j*(z+b^2),hm⟩ (v^2) (-j*(v^2-b^2))
  exact hr.trans (mul_comm _ _)

#print axioms actualKMSpinPlusMixedAmbient_conormal_class
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
