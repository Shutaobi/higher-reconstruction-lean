import HigherReconstruction.D5GeoSameCentralArc
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine
open GenericDoubleRoot Singular Weyl
open scoped TensorProduct
universe u
variable {K : Type u} [Field K] [Algebra (Cartan K) (Base K)]
attribute [local instance] pointScalar residueScalar
attribute [local instance high] Algebra.toModule
variable {N P : Type u} [AddCommGroup N] [Module (Cartan K) N]
    [AddCommGroup P] [Module (Cartan K) P]

def markedCentralTerm (c : K) (mark : algebraMap (Cartan K) (Base K) = parameter c) :
    K ⊗[Base K] (Base K ⊗[Cartan K] N) ≃ₗ[K] K ⊗[Cartan K] N := by
  letI := point_tower c mark
  exact centralTerm N

theorem markedCentralOriginal (c : K) (mark : algebraMap (Cartan K) (Base K) = parameter c)
    (x : N) :
    markedCentralTerm c mark ((1 : K) ⊗ₜ[Base K] ((1 : Base K) ⊗ₜ[Cartan K] x)) =
      (1 : K) ⊗ₜ[Cartan K] x := by
  letI := point_tower c mark
  exact read_original x

theorem markedCentralRestriction (c : K) (mark : algebraMap (Cartan K) (Base K) = parameter c)
    (f : N →ₗ[Cartan K] P) (x : K ⊗[Base K] (Base K ⊗[Cartan K] N)) :
    f.baseChange K (markedCentralTerm c mark x) =
      markedCentralTerm c mark (((f.baseChange (Base K)).baseChange K) x) := by
  letI := point_tower c mark
  exact read_restriction f x

#print axioms markedCentralTerm
#print axioms markedCentralOriginal
#print axioms markedCentralRestriction
end HigherReconstruction.D5Contact.Formal.Geometry.Affine
