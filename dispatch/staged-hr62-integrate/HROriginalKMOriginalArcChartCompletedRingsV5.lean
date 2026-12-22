import HROriginalKMOriginalArcAdicMaps

/-! Both structure maps into the actual completed chart agree over
the contraction target. Prove it by the universal algebra map,
not by synthesizing an elaborated tensor-balance class for this ring. -/

open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings

open GenericDoubleRoot Weyl Singular HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMOriginalWireArcUniversalLift KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
universe u

private theorem tensor_same_scalar (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [SMulCommClass R R A] :
    (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom.comp (algebraMap R B) =
      (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B).toRingHom.comp (algebraMap R A) := by
  let l : A →ₐ[R] A ⊗[R] B := Algebra.TensorProduct.includeLeft
  let r : B →ₐ[R] A ⊗[R] B := Algebra.TensorProduct.includeRight
  apply RingHom.ext
  intro a
  exact (r.commutes a).trans (l.commutes a).symm

variable {K : Type u} [Field K] [CharZero K]
variable (c : K) {E : Type u} [CommRing E]
variable (q : KMOverlap.UniversalSixth.HROriginalWireBase.Surface K →+* E)
variable (i : K) (hi : i ^ 2 = -1)

theorem completedTargetAndChart_agree :
    (firstArcToSecondArcTensor c q i hi).comp (affineTargetToFirstArc c q i hi) =
      (completedTargetToSecondArcTensor c q i hi).comp (morphism c) := by
  letI : Algebra (Surface c) (firstArcTensor c q) := chartAffineContractionAlgebra c q i hi
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  letI : SMulCommClass (Surface c) (Surface c) (Local.BaseRing c) :=
    ⟨fun a b x => by
      simp only [Algebra.smul_def]
      ac_rfl⟩
  exact tensor_same_scalar (Surface c) (Local.BaseRing c) (firstArcTensor c q)

#print axioms wireAndDisk_agree_inFirstArc
#print axioms affineTargetToFirstArc_reads_disk
#print axioms affineTargetToFirstArc_reads_wire
#print axioms completedTargetAndChart_agree

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
