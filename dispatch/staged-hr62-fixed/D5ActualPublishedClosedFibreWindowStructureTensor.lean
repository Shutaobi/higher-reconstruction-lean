import D5ActualPublishedClosedFibreSameOldUSectionTensor
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! The target of the pulled original marked projection on each
literal nonreduced fibre window is the actual structure sections.
The right-unit comparison uses the exact original rho, and does not
assert that the whole bundle has been installed as a sheaf. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedNamedFibre
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)
variable (I : Finset (Option (Fin 5)))

local notation "Aχ" => NativeD5OriginalKappaOldWindowRing K I
local notation "Bχ" => NativeD5OriginalKappaFibreWindowRing K c i hi I

def nativeD5OriginalKappaFibreWindowStructureTensorEquiv :
    letI : Algebra Aχ Bχ := nativeD5OriginalKappaWindowAlgebra K c i hi I
    (Bχ ⊗[Aχ] Aχ) ≃ₗ[Bχ] Bχ := by
  letI : Algebra Aχ Bχ := nativeD5OriginalKappaWindowAlgebra K c i hi I
  exact TensorProduct.AlgebraTensorModule.rid Aχ Bχ Bχ

theorem nativeD5OriginalKappaFibreWindowStructureTensorEquiv_tmul (b : Bχ) (a : Aχ) :
    letI : Algebra Aχ Bχ := nativeD5OriginalKappaWindowAlgebra K c i hi I
    nativeD5OriginalKappaFibreWindowStructureTensorEquiv K c i hi I (b ⊗ₜ[Aχ] a) =
      (actualKappaOriginalOldWindowScalar K c i hi I).hom a * b := by
  letI : Algebra Aχ Bχ := nativeD5OriginalKappaWindowAlgebra K c i hi I
  change TensorProduct.AlgebraTensorModule.rid Aχ Bχ Bχ (b ⊗ₜ[Aχ] a) = _
  rw [TensorProduct.AlgebraTensorModule.rid_tmul]
  exact Algebra.smul_def a b

#print axioms nativeD5OriginalKappaFibreWindowStructureTensorEquiv
#print axioms nativeD5OriginalKappaFibreWindowStructureTensorEquiv_tmul
end HigherReconstruction.D5ActualAffine
end
