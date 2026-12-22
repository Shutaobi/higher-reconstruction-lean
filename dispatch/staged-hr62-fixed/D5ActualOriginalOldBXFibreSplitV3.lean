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

private theorem nativeD5OriginalOldBXFibreUnit_tmul (s : F) (r : Q K) :
    letI : Algebra (Q K) F := (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
    nativeD5OriginalOldBXFibreUnit f hf D (s ⊗ₜ[Q K] r) =
      s ⊗ₜ[Q K] nativeD5OriginalOldBXSectionsUnit D r := rfl

private theorem nativeD5OriginalOldBXFibreProjection_tmul
    (s : F) (x : NativeD5OriginalOldBXSections K U) :
    letI : Algebra (Q K) F := (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
    nativeD5OriginalOldBXFibreProjection f hf D (s ⊗ₜ[Q K] x) =
      s ⊗ₜ[Q K] (show Q K from nativeD5OriginalOldBXSectionsProjection D x) := rfl

theorem nativeD5OriginalOldBXFibre_split :
    letI : Algebra (Q K) F := (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
    (nativeD5OriginalOldBXFibreProjection f hf D).comp (nativeD5OriginalOldBXFibreUnit f hf D) =
      LinearMap.id := by
  letI : Algebra (Q K) F := (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
  apply TensorProduct.AlgebraTensorModule.ext
  intro s r
  have h : nativeD5OriginalOldBXSectionsProjection D (nativeD5OriginalOldBXSectionsUnit D r) = r :=
    DFunLike.congr_fun (nativeD5OriginalOldBXSections_split D) r
  calc
    _ = nativeD5OriginalOldBXFibreProjection f hf D
        (s ⊗ₜ[Q K] nativeD5OriginalOldBXSectionsUnit D r) :=
      congrArg (nativeD5OriginalOldBXFibreProjection f hf D)
        (nativeD5OriginalOldBXFibreUnit_tmul f hf D s r)
    _ = s ⊗ₜ[Q K] (show Q K from
        nativeD5OriginalOldBXSectionsProjection D (nativeD5OriginalOldBXSectionsUnit D r)) :=
      nativeD5OriginalOldBXFibreProjection_tmul f hf D s _
    _ = _ := congrArg (fun z : Q K => s ⊗ₜ[Q K] z) h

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
