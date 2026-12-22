import HigherReconstruction.DiagonalBRTVLiteralEvenIntertwiner31
import HigherReconstruction.DiagonalBRTVLiteralFinPermutationParity31

/-! The actual normalized finite-index object and the original
factorization are joined by genuine strictly closed even permutations
of the original literal table. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] {f : A} (φ : k →+* A)
set_option maxRecDepth 5350
set_option synthInstance.maxHeartbeats 155000
private abbrev literalSkeletonLocalTable31 (φ : k →+* A) (f : A) := (Z2.literal φ f).dg
local notation "ℒ" => literalSkeletonLocalTable31 φ f

def literalFinSkeletonNormLabel31 (Q : Z2.Label f) : Z2.Label f :=
  literalFiniteIndexSkeletonLabel31 (literalFiniteIndexNormalizeFactor31 Q.down)

def literalFinSkeletonForwardZMap31 (Q : Z2.Label f) :
    (ℒ).ZMap Q (literalFinSkeletonNormLabel31 Q) 0 :=
  literalClosedOfEvenIntertwiner31 φ (literalFinPermutation_forward31 Q.down)
    (literalFinPermutation_forwardEven31 Q.down)
    (literalFinPermutation_intertwines31 (Fintype.equivFin Q.down.size.idx) Q.down.D)

def literalFinSkeletonBackwardZMap31 (Q : Z2.Label f) :
    (ℒ).ZMap (literalFinSkeletonNormLabel31 Q) Q 0 := by
  classical
  exact literalClosedOfEvenIntertwiner31 φ (literalFinPermutation_backward31 Q.down)
    (literalFinPermutation_backwardEven31 Q.down)
    (literalFinPermutation_intertwines_inverse31 (Fintype.equivFin Q.down.size.idx) Q.down.D)

#print axioms literalFinSkeletonForwardZMap31
#print axioms literalFinSkeletonBackwardZMap31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
