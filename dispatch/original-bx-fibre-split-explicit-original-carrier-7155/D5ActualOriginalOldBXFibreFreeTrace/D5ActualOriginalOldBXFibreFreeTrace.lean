import D5ActualOriginalOldBXFibreSplit
import D5ActualFiniteBasisEndTraceRank

/-! The marked free vertex on the original BX field tensor has trace
one. Its retracted object is the actual scalar-extended O on that
window; its singleton basis comes from the actual right tensor unit. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
open scoped TensorProduct
universe u v
variable {K : Type u} [Field K] [CharZero K]
variable {F : Type u} [Field F] (f : HROriginalWireBase.Surface K →+* F) (hf : Function.Injective f)
local notation "Q" => NativeD5OriginalOldBXSectionRing

def nativeD5OriginalOldBXFibreStructureBasis :
    letI : Algebra (Q K) F := (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
    Module.Basis (Fin 1) F (F ⊗[Q K] Q K) := by
  letI : Algebra (Q K) F := (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
  exact (Module.Basis.singleton (Fin 1) F).map (TensorProduct.AlgebraTensorModule.rid (Q K) F F).symm

theorem nativeD5OriginalOldBXFibreTrace_free
    {U : (independentOldRawScheme K).Modules} (D : NativeActualOriginalKarMarkedChoice U)
    {I : Type v} [Fintype I] [DecidableEq I]
    (b : letI : Algebra (Q K) F := (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
      Module.Basis I F (F ⊗[Q K] NativeD5OriginalOldBXSections K U)) :
    letI := nativeActualOldCartanEndAlgebra U
    letI : Algebra (Q K) F := (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
    nativeActualBasisMatrixTrace b
      (nativeD5OriginalOldBXFibreEnd K f hf U (D.actualOrdinaryDiagram.E none)) = 1 := by
  letI := nativeActualOldCartanEndAlgebra U
  letI : Algebra (Q K) F := (nativeD5OriginalOldBXFieldRead K f hf).toAlgebra
  rw [nativeD5OriginalOldBXFibreEnd_reads_split_projector]
  exact (nativeActualBasisMatrixTrace_retract b (nativeD5OriginalOldBXFibreStructureBasis f hf)
      (nativeD5OriginalOldBXFibreUnit f hf D) (nativeD5OriginalOldBXFibreProjection f hf D)
      (nativeD5OriginalOldBXFibre_split f hf D)).trans (by simp)

#print axioms nativeD5OriginalOldBXFibreStructureBasis
#print axioms nativeD5OriginalOldBXFibreTrace_free
end HigherReconstruction.D5ActualAffine
end
