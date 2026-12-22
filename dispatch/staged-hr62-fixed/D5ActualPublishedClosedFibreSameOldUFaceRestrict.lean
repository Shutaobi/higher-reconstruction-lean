import D5ActualPublishedClosedFibreSameOldUFaceScalar
import D5ActualTensorFaceRestrict

/-! The tensor restriction of the actual same U on the original
nonreduced finite faces. Its linear coefficient is the actual
fibre ring restriction; on the generators it reads the original
old U restriction, not a renaming or a substitute module. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedNamedFibre
universe u

variable (K : Type u) [Field K] [CharZero K]
variable {I J : Finset (Option (Fin 5))} (h : I ⊆ J)
variable (c i : K) (hi : i ^ 2 = -1)
variable (U : (independentOldRawScheme K).Modules)

local notation "Aχ" => NativeD5OriginalKappaOldWindowRing K
local notation "Bχ" => NativeD5OriginalKappaFibreWindowRing K c i hi
local notation "Mχ" => NativeD5OriginalKappaOldWindowUSections K U

def nativeD5OriginalKappaOldUWindowTensorRestrict :
    letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
    letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
    letI : Module (Bχ I) (Bχ J ⊗[Aχ J] Mχ J) :=
      Module.compHom (Bχ J ⊗[Aχ J] Mχ J) (nativeD5OriginalKappaFibreWindowRingRestrict K h c i hi)
    (Bχ I ⊗[Aχ I] Mχ I) →ₗ[Bχ I] (Bχ J ⊗[Aχ J] Mχ J) := by
  letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
  letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
  exact nativeActualTensorFaceRestrict
    (nativeD5OriginalKappaOldWindowRingRestrict K h)
    (nativeD5OriginalKappaFibreWindowRingRestrict K h c i hi)
    (nativeD5OriginalKappaOldWindowModuleRestrict K h U)
    (nativeD5OriginalKappaWindowRingRestrict_square K h c i hi)
    (nativeD5OriginalKappaOldWindowModuleRestrict_smul K h U)

theorem nativeD5OriginalKappaOldUWindowTensorRestrict_tmul (b : Bχ I) (x : Mχ I) :
    letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
    letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
    nativeD5OriginalKappaOldUWindowTensorRestrict K h c i hi U (b ⊗ₜ[Aχ I] x) =
      nativeD5OriginalKappaFibreWindowRingRestrict K h c i hi b ⊗ₜ[Aχ J]
        nativeD5OriginalKappaOldWindowModuleRestrict K h U x := by
  letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
  letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
  exact nativeActualTensorFaceRestrict_tmul
    (nativeD5OriginalKappaOldWindowRingRestrict K h)
    (nativeD5OriginalKappaFibreWindowRingRestrict K h c i hi)
    (nativeD5OriginalKappaOldWindowModuleRestrict K h U)
    (nativeD5OriginalKappaWindowRingRestrict_square K h c i hi)
    (nativeD5OriginalKappaOldWindowModuleRestrict_smul K h U) b x

#print axioms nativeD5OriginalKappaOldUWindowTensorRestrict
#print axioms nativeD5OriginalKappaOldUWindowTensorRestrict_tmul
end HigherReconstruction.D5ActualAffine
end
