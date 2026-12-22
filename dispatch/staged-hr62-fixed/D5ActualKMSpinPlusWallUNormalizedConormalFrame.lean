import D5ActualKMSpinPlusWallUAmbientHUnit
import D5ActualKMSpinPlusWallULocalizedAxisKernel
import D5ActualWallPrincipalConormalEquiv

/-! The exact U principal kernel uses the regular generator
normalized by the inverse of the same actual H. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualKMSpinPlusWallUNormalizedGenerator : ActualKMSpinPlusWallUAmbientOpen K :=
  actualKMSpinPlusWallUAmbientHInverse K * actualKMSpinPlusWallUAxisGenerator K

theorem actualKMSpinPlusWallUNormalized_ker :
    RingHom.ker (actualKMSpinPlusWallULocalizedAxis K) =
      actualWallPrincipalIdeal (actualKMSpinPlusWallUNormalizedGenerator K) := by
  have hJ : IsUnit (actualKMSpinPlusWallUAmbientHInverse K) :=
    isUnit_iff_exists_inv.mpr ⟨actualKMSpinPlusWallUAmbientH K, actualKMSpinPlusWallUAmbientHInverse_mul K⟩
  exact (actualKMSpinPlusWallULocalizedAxis_ker K).trans
    (Ideal.span_singleton_mul_left_unit hJ (actualKMSpinPlusWallUAxisGenerator K)).symm

theorem actualKMSpinPlusWallUNormalized_regular :
    IsLeftRegular (actualKMSpinPlusWallUNormalizedGenerator K) := by
  let A := ActualKMSpinPlusWallUAmbientOpen K
  let H := actualKMSpinPlusWallUAmbientH K
  let j := actualKMSpinPlusWallUAmbientHInverse K
  let r := actualKMSpinPlusWallUAxisGenerator K
  have h1 : H*j = 1 := by
    calc
      _ = j*H := by ring
      _ = 1 := actualKMSpinPlusWallUAmbientHInverse_mul K
  have cancel (x : A) : H*((j*r)*x) = r*x := by
    calc
      _ = (H*j)*(r*x) := by ring
      _ = _ := by rw [h1,one_mul]
  intro x y h
  exact (actualKMSpinPlusWallUAxisGenerator_regular K)
    ((cancel x).symm.trans ((congrArg (fun a : A => H*a) h).trans (cancel y)))

def actualKMSpinPlusWallUNormalizedConormalFrame :
    (ActualKMSpinPlusWallUAmbientOpen K ⧸
      (actualWallPrincipalIdeal (actualKMSpinPlusWallUNormalizedGenerator K) :
        Submodule (ActualKMSpinPlusWallUAmbientOpen K) (ActualKMSpinPlusWallUAmbientOpen K))) ≃ₗ[
        ActualKMSpinPlusWallUAmbientOpen K]
      ActualWallPrincipalConormal (actualKMSpinPlusWallUNormalizedGenerator K) :=
  actualWallPrincipalConormalEquiv _ (actualKMSpinPlusWallUNormalized_regular K)

#print axioms actualKMSpinPlusWallUNormalized_ker
#print axioms actualKMSpinPlusWallUNormalized_regular
#print axioms actualKMSpinPlusWallUNormalizedConormalFrame
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
