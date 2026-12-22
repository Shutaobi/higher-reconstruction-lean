import D5ActualPublishedClosedFibreSameOldUMarkedTensorFace
import D5ActualPublishedClosedFibreWindowStructureTensor

/-! After the canonical tensor right-unit equivalence, the
structure tensor restriction is exactly the original fibre ring
restriction on the two literal opens, not a new scalar map. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedNamedFibre
universe u

variable {K : Type u} [Field K] [CharZero K]
variable {I J : Finset (Option (Fin 5))} (h : I ⊆ J)
variable (c i : K) (hi : i ^ 2 = -1)
local notation "Aχ" => NativeD5OriginalKappaOldWindowRing K
local notation "Bχ" => NativeD5OriginalKappaFibreWindowRing K c i hi
local notation "βχ" => nativeD5OriginalKappaFibreWindowRingRestrict K h c i hi
local notation "αχ" => nativeD5OriginalKappaOldWindowRingRestrict K h
local notation "ρ" => actualKappaOriginalOldWindowScalar K c i hi

theorem nativeD5OriginalKappaFibreWindowStructureTensorEquiv_face :
    letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
    letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
    ∀ z : Bχ I ⊗[Aχ I] Aχ I,
      nativeD5OriginalKappaFibreWindowStructureTensorEquiv K c i hi J
          (nativeD5OriginalKappaFibreWindowStructureTensorRestrict h c i hi z) =
        βχ (nativeD5OriginalKappaFibreWindowStructureTensorEquiv K c i hi I z) := by
  letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
  letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
  let g := nativeD5OriginalKappaFibreWindowStructureTensorRestrict h c i hi
  let eI := nativeD5OriginalKappaFibreWindowStructureTensorEquiv K c i hi I
  let eJ := nativeD5OriginalKappaFibreWindowStructureTensorEquiv K c i hi J
  intro z
  change eJ (g z) = βχ (eI z)
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b a =>
    calc
      eJ (g (b ⊗ₜ[Aχ I] a)) = eJ (βχ b ⊗ₜ[Aχ J] αχ a) :=
        congrArg eJ (nativeD5OriginalKappaFibreWindowStructureTensorRestrict_tmul h c i hi b a)
      _ = (ρ J).hom (αχ a) * βχ b :=
        nativeD5OriginalKappaFibreWindowStructureTensorEquiv_tmul K c i hi J (βχ b) (αχ a)
      _ = βχ ((ρ I).hom a) * βχ b :=
        congrArg (fun t : Bχ J => t * βχ b)
          (nativeD5OriginalKappaWindowRingRestrict_square K h c i hi a)
      _ = βχ ((ρ I).hom a * b) := (map_mul βχ ((ρ I).hom a) b).symm
      _ = βχ (eI (b ⊗ₜ[Aχ I] a)) :=
        congrArg βχ (nativeD5OriginalKappaFibreWindowStructureTensorEquiv_tmul K c i hi I b a).symm

#print axioms nativeD5OriginalKappaFibreWindowStructureTensorEquiv_face
end HigherReconstruction.D5ActualAffine
end
