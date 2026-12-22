import D5ActualPublishedClosedFibreSameOldUMarkedTensor
import D5ActualPublishedClosedFibreSameOldUMarkedSectionsFace
import D5ActualPublishedClosedFibreSameOldUFaceRestrict

/-! The actual rho-base changes of the original j,p commute with
the actual restrictions of the same old U on nonreduced fibre faces.
The scalar tensor restriction is the specialization to the actual old
structure module, so both squares use the same original ring arrows. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
universe u

variable {K : Type u} [Field K] [CharZero K]
variable {I J : Finset (Option (Fin 5))} (h : I ⊆ J)
variable (c i : K) (hi : i ^ 2 = -1)
variable {U : (independentOldRawScheme K).Modules} (D : NativeActualOriginalKarMarkedChoice U)

local notation "Aχ" => NativeD5OriginalKappaOldWindowRing K
local notation "Bχ" => NativeD5OriginalKappaFibreWindowRing K c i hi
local notation "Mχ" => NativeD5OriginalKappaOldWindowUSections K U
local notation "βχ" => nativeD5OriginalKappaFibreWindowRingRestrict K h c i hi
local notation "αχ" => nativeD5OriginalKappaOldWindowRingRestrict K h

def nativeD5OriginalKappaFibreWindowStructureTensorRestrict :
    letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
    letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
    letI : Module (Bχ I) (Bχ J ⊗[Aχ J] Aχ J) := Module.compHom (Bχ J ⊗[Aχ J] Aχ J) βχ
    (Bχ I ⊗[Aχ I] Aχ I) →ₗ[Bχ I] (Bχ J ⊗[Aχ J] Aχ J) := by
  letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
  letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
  exact nativeD5OriginalKappaOldUWindowTensorRestrict K h c i hi
    (nativeStructureModule (independentOldRawScheme K))

theorem nativeD5OriginalKappaFibreWindowStructureTensorRestrict_tmul
    (b : Bχ I) (a : Aχ I) :
    letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
    letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
    nativeD5OriginalKappaFibreWindowStructureTensorRestrict h c i hi (b ⊗ₜ[Aχ I] a) =
      βχ b ⊗ₜ[Aχ J] αχ a :=
  nativeD5OriginalKappaOldUWindowTensorRestrict_tmul K h c i hi
    (nativeStructureModule (independentOldRawScheme K)) b a

theorem nativeD5OriginalKappaOldUMarkedTensorUnit_face :
    letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
    letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
    ∀ z : Bχ I ⊗[Aχ I] Aχ I,
      nativeD5OriginalKappaOldUWindowTensorRestrict K h c i hi U
          (nativeD5OriginalKappaOldUMarkedTensorUnit c i hi D I z) =
        nativeD5OriginalKappaOldUMarkedTensorUnit c i hi D J
          (nativeD5OriginalKappaFibreWindowStructureTensorRestrict h c i hi z) := by
  letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
  letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
  let f := nativeD5OriginalKappaOldUWindowTensorRestrict K h c i hi U
  let g := nativeD5OriginalKappaFibreWindowStructureTensorRestrict h c i hi
  let jI := nativeD5OriginalKappaOldUMarkedTensorUnit c i hi D I
  let jJ := nativeD5OriginalKappaOldUMarkedTensorUnit c i hi D J
  let vI := nativeD5OriginalKappaOldUMarkedSectionsUnit D I
  let vJ := nativeD5OriginalKappaOldUMarkedSectionsUnit D J
  let r := nativeD5OriginalKappaOldWindowModuleRestrict K h U
  intro z
  change f (jI z) = jJ (g z)
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b a =>
    calc
      f (jI (b ⊗ₜ[Aχ I] a)) = f (b ⊗ₜ[Aχ I] vI a) :=
        congrArg f (nativeD5OriginalKappaOldUMarkedTensorUnit_tmul c i hi D I b a)
      _ = βχ b ⊗ₜ[Aχ J] r (vI a) :=
        nativeD5OriginalKappaOldUWindowTensorRestrict_tmul K h c i hi U b (vI a)
      _ = βχ b ⊗ₜ[Aχ J] vJ (αχ a) :=
        congrArg (fun x : Mχ J => βχ b ⊗ₜ[Aχ J] x)
          (nativeD5OriginalKappaOldUMarkedSectionsUnit_face D h a)
      _ = jJ (βχ b ⊗ₜ[Aχ J] αχ a) :=
        (nativeD5OriginalKappaOldUMarkedTensorUnit_tmul c i hi D J (βχ b) (αχ a)).symm
      _ = jJ (g (b ⊗ₜ[Aχ I] a)) :=
        congrArg jJ (nativeD5OriginalKappaFibreWindowStructureTensorRestrict_tmul h c i hi b a).symm

theorem nativeD5OriginalKappaOldUMarkedTensorProjection_face :
    letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
    letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
    ∀ z : Bχ I ⊗[Aχ I] Mχ I,
      nativeD5OriginalKappaFibreWindowStructureTensorRestrict h c i hi
          (nativeD5OriginalKappaOldUMarkedTensorProjection c i hi D I z) =
        nativeD5OriginalKappaOldUMarkedTensorProjection c i hi D J
          (nativeD5OriginalKappaOldUWindowTensorRestrict K h c i hi U z) := by
  letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
  letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
  let f := nativeD5OriginalKappaOldUWindowTensorRestrict K h c i hi U
  let g := nativeD5OriginalKappaFibreWindowStructureTensorRestrict h c i hi
  let pI := nativeD5OriginalKappaOldUMarkedTensorProjection c i hi D I
  let pJ := nativeD5OriginalKappaOldUMarkedTensorProjection c i hi D J
  let vI := nativeD5OriginalKappaOldUMarkedSectionsProjection D I
  let vJ := nativeD5OriginalKappaOldUMarkedSectionsProjection D J
  let r := nativeD5OriginalKappaOldWindowModuleRestrict K h U
  intro z
  change g (pI z) = pJ (f z)
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b x =>
    calc
      g (pI (b ⊗ₜ[Aχ I] x)) = g (b ⊗ₜ[Aχ I] vI x) :=
        congrArg g (nativeD5OriginalKappaOldUMarkedTensorProjection_tmul c i hi D I b x)
      _ = βχ b ⊗ₜ[Aχ J] αχ (vI x) :=
        nativeD5OriginalKappaFibreWindowStructureTensorRestrict_tmul h c i hi b (vI x)
      _ = βχ b ⊗ₜ[Aχ J] vJ (r x) :=
        congrArg (fun t : Aχ J => βχ b ⊗ₜ[Aχ J] t)
          (nativeD5OriginalKappaOldUMarkedSectionsProjection_face D h x)
      _ = pJ (βχ b ⊗ₜ[Aχ J] r x) :=
        (nativeD5OriginalKappaOldUMarkedTensorProjection_tmul c i hi D J (βχ b) (r x)).symm
      _ = pJ (f (b ⊗ₜ[Aχ I] x)) :=
        congrArg pJ (nativeD5OriginalKappaOldUWindowTensorRestrict_tmul K h c i hi U b x).symm

#print axioms nativeD5OriginalKappaFibreWindowStructureTensorRestrict
#print axioms nativeD5OriginalKappaFibreWindowStructureTensorRestrict_tmul
#print axioms nativeD5OriginalKappaOldUMarkedTensorUnit_face
#print axioms nativeD5OriginalKappaOldUMarkedTensorProjection_face
end HigherReconstruction.D5ActualAffine
end
