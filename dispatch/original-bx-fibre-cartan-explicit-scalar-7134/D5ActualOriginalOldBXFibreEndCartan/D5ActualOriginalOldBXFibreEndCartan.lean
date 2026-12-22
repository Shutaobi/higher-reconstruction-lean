import D5ActualOriginalOldBXFibreEnd
import D5ActualOriginalKarMarkedChoice

/-! The native old U action on the faithful BX field tensor reads
the actual original Cartan scalars. The field action is the one
constructed by base change of the actual sections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalCartanBase
open scoped TensorProduct
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {F : Type u} [Field F] (f : HROriginalWireBase.Surface K →+* F) (hf : Function.Injective f)

theorem nativeD5OriginalOldBXFibreEnd_Cartan_tmul
    (U : (independentOldRawScheme K).Modules) (b : OriginalParameters K)
    (r : F) (x : NativeD5OriginalOldBXSections K U) :
    letI := nativeActualOldCartanEndAlgebra U
    letI : Algebra (NativeD5OriginalOldBXSectionRing K) F :=
      (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
    nativeD5OriginalOldBXFibreEnd K f hf U (algebraMap (OriginalParameters K) (End U) b)
        (r ⊗ₜ[NativeD5OriginalOldBXSectionRing K] x) =
      (f (originalBToSurface K b) * r) ⊗ₜ[NativeD5OriginalOldBXSectionRing K] x := by
  letI := nativeActualOldCartanEndAlgebra U
  letI : Algebra (NativeD5OriginalOldBXSectionRing K) F :=
    (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
  have he : evalLinear (nativeD5OriginalOldBXWindow K) U
      (algebraMap (OriginalParameters K) (End U) b) x =
        nativeD5OriginalOldBXLocalCartan K b • x :=
    nativeActualGlobalEnd_scalar_reads U (nativeD5OriginalOldBXGlobalCartan K b)
      (nativeD5OriginalOldBXWindow K) x
  rw [nativeD5OriginalOldBXFibreEnd_tmul, he, TensorProduct.tmul_smul]
  have hs : (show NativeD5OriginalOldBXSectionRing K from nativeD5OriginalOldBXLocalCartan K b) • r =
      nativeD5OriginalOldBXFieldRead K f hf (nativeD5OriginalOldBXLocalCartan K b) * r :=
    RingHom.smul_toAlgebra (nativeD5OriginalOldBXFieldRead K f hf)
      (nativeD5OriginalOldBXLocalCartan K b) r
  have hb : nativeD5OriginalOldBXFieldRead K f hf (nativeD5OriginalOldBXLocalCartan K b) =
      f (originalBToSurface K b) :=
    DFunLike.congr_fun (nativeD5OriginalOldBXFieldRead_Cartan K f hf) b
  exact congrArg (fun u : F => u ⊗ₜ[NativeD5OriginalOldBXSectionRing K] x)
    (hs.trans (congrArg (fun u : F => u * r) hb))

theorem nativeD5OriginalOldBXFibreEnd_Cartan
    (U : (independentOldRawScheme K).Modules) (b : OriginalParameters K) :
    letI := nativeActualOldCartanEndAlgebra U
    letI : Algebra (NativeD5OriginalOldBXSectionRing K) F :=
      (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
    nativeD5OriginalOldBXFibreEnd K f hf U (algebraMap (OriginalParameters K) (End U) b) =
      algebraMap F (Module.End F
        (F ⊗[NativeD5OriginalOldBXSectionRing K] NativeD5OriginalOldBXSections K U))
        (f (originalBToSurface K b)) := by
  letI := nativeActualOldCartanEndAlgebra U
  letI : Algebra (NativeD5OriginalOldBXSectionRing K) F :=
    (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
  apply TensorProduct.AlgebraTensorModule.ext
  intro r x
  rw [nativeD5OriginalOldBXFibreEnd_Cartan_tmul, Module.algebraMap_end_apply,
    TensorProduct.smul_tmul', smul_eq_mul]

#print axioms nativeD5OriginalOldBXFibreEnd_Cartan_tmul
#print axioms nativeD5OriginalOldBXFibreEnd_Cartan
end HigherReconstruction.D5ActualAffine
end
