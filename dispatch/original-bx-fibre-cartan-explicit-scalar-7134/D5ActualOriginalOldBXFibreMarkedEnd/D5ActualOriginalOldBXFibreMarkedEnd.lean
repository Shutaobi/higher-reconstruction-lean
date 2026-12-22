import D5ActualOriginalOldBXFibreEndCartan

/-! The actual old marked End acts over the original Cartan on the
faithful BX field fibre of that same U. In particular the free
vertex is still the originally given projection–inclusion. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalCartanBase
open scoped TensorProduct
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {F : Type u} [Field F] (f : HROriginalWireBase.Surface K →+* F) (hf : Function.Injective f)

def nativeD5OriginalOldBXFibreEndCartanAlg (U : (independentOldRawScheme K).Modules) :
    letI := nativeActualOldCartanEndAlgebra U
    letI : Algebra (NativeD5OriginalOldBXSectionRing K) F :=
      (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
    letI : Algebra (OriginalParameters K) (Module.End F
      (F ⊗[NativeD5OriginalOldBXSectionRing K] NativeD5OriginalOldBXSections K U)) :=
      Algebra.compHom _ (f.comp (originalBToSurface K))
    End U →ₐ[OriginalParameters K] Module.End F
      (F ⊗[NativeD5OriginalOldBXSectionRing K] NativeD5OriginalOldBXSections K U) := by
  letI := nativeActualOldCartanEndAlgebra U
  letI : Algebra (NativeD5OriginalOldBXSectionRing K) F :=
    (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
  letI : Algebra (OriginalParameters K) (Module.End F
      (F ⊗[NativeD5OriginalOldBXSectionRing K] NativeD5OriginalOldBXSections K U)) :=
    Algebra.compHom _ (f.comp (originalBToSurface K))
  exact { nativeD5OriginalOldBXFibreEnd K f hf U with
    commutes' := fun b => nativeD5OriginalOldBXFibreEnd_Cartan K f hf U b }

theorem nativeD5OriginalOldBXFibreEnd_reads_free
    {U : (independentOldRawScheme K).Modules} (D : NativeActualOriginalKarMarkedChoice U)
    (r : F) (x : NativeD5OriginalOldBXSections K U) :
    letI := nativeActualOldCartanEndAlgebra U
    letI : Algebra (NativeD5OriginalOldBXSectionRing K) F :=
      (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
    nativeD5OriginalOldBXFibreEnd K f hf U (D.actualOrdinaryDiagram.E none)
      (r ⊗ₜ[NativeD5OriginalOldBXSectionRing K] x) =
        r ⊗ₜ[NativeD5OriginalOldBXSectionRing K]
          (evalLinear (nativeD5OriginalOldBXWindow K) U (D.projection ≫ D.unit) x) := by
  letI := nativeActualOldCartanEndAlgebra U
  letI : Algebra (NativeD5OriginalOldBXSectionRing K) F :=
    (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
  rw [D.actualOrdinaryDiagram_reads_free, nativeD5OriginalOldBXFibreEnd_tmul]

#print axioms nativeD5OriginalOldBXFibreEndCartanAlg
#print axioms nativeD5OriginalOldBXFibreEnd_reads_free
end HigherReconstruction.D5ActualAffine
end
