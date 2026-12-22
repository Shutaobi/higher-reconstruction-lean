import D5ActualOriginalOldBXSectionsSplit
import D5ActualOriginalOldBXFibreEnd

/-! The original BX sections of the chosen O summand split on the
same actual faithful field fibre. Under the previously constructed
field action the free vertex acts by this very split projector. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
open scoped TensorProduct
universe u
variable {K : Type u} [Field K] [CharZero K]
variable {F : Type u} [Field F] (f : HROriginalWireBase.Surface K →+* F) (hf : Function.Injective f)
variable {U : (independentOldRawScheme K).Modules} (D : NativeActualOriginalKarMarkedChoice U)

local notation "Q" => NativeD5OriginalOldBXSectionRing

def nativeD5OriginalOldBXFibreUnit :
    letI : Algebra (Q K) F := (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
    (F ⊗[Q K] Q K) →ₗ[F] (F ⊗[Q K] NativeD5OriginalOldBXSections K U) := by
  letI : Algebra (Q K) F := (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
  exact (nativeD5OriginalOldBXSectionsUnit D).baseChange F

def nativeD5OriginalOldBXFibreProjection :
    letI : Algebra (Q K) F := (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
    (F ⊗[Q K] NativeD5OriginalOldBXSections K U) →ₗ[F] (F ⊗[Q K] Q K) := by
  letI : Algebra (Q K) F := (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
  exact (nativeD5OriginalOldBXSectionsProjection D).baseChange F

theorem nativeD5OriginalOldBXFibre_split :
    letI : Algebra (Q K) F := (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
    (nativeD5OriginalOldBXFibreProjection f hf D).comp (nativeD5OriginalOldBXFibreUnit f hf D) =
      LinearMap.id := by
  letI : Algebra (Q K) F := (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
  change ((nativeD5OriginalOldBXSectionsProjection D).baseChange F).comp
    ((nativeD5OriginalOldBXSectionsUnit D).baseChange F) = _
  rw [← LinearMap.baseChange_comp, nativeD5OriginalOldBXSections_split, LinearMap.baseChange_id]

theorem nativeD5OriginalOldBXFibreEnd_reads_split_projector :
    letI := nativeActualOldCartanEndAlgebra U
    letI : Algebra (Q K) F := (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
    nativeD5OriginalOldBXFibreEnd K f hf U (D.actualOrdinaryDiagram.E none) =
      (nativeD5OriginalOldBXFibreUnit f hf D).comp
        (nativeD5OriginalOldBXFibreProjection f hf D) := by
  letI := nativeActualOldCartanEndAlgebra U
  letI : Algebra (Q K) F := (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
  apply TensorProduct.AlgebraTensorModule.ext
  intro r x
  rw [nativeD5OriginalOldBXFibreEnd_tmul]
  change r ⊗ₜ[Q K] _ = r ⊗ₜ[Q K]
    ((nativeD5OriginalOldBXSectionsUnit D) ((nativeD5OriginalOldBXSectionsProjection D) x))
  exact congrArg (fun z : NativeD5OriginalOldBXSections K U => r ⊗ₜ[Q K] z)
    (DFunLike.congr_fun (nativeD5OriginalOldBXSections_reads_mark D) x)

#print axioms nativeD5OriginalOldBXFibre_split
#print axioms nativeD5OriginalOldBXFibreEnd_reads_split_projector
end HigherReconstruction.D5ActualAffine
end
