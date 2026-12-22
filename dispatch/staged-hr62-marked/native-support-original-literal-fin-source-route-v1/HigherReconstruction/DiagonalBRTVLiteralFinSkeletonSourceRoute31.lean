import HigherReconstruction.DiagonalBRTVLiteralFinSkeletonEmbedding31
import HigherReconstruction.DiagonalBRTVLiteralFinSkeletonFixedMatch31

/-! Genuine source-only quasi-equivalence: the actual smaller code
labels are fully included, and genuine original permutation matches
give density on the unchanged entire original source. This is not
a comparison to SY, an ordinary η, or a small τ. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A)

theorem literalFinSkeletonEmbedding_dense31 (f : A) (Q : Z2.Label f) :
    ∃ X : (literalFinSkeletonFullCategory31 φ f).Obj,
      Nonempty ((Z2.literal φ f).dg.Match ((literalFinSkeletonEmbedding31 φ f).obj X) Q) :=
  ⟨literalFiniteIndexNormalizeFactor31 Q.down,literalFinSkeleton_fixedMatch_nonempty31 φ Q⟩

def literalFinSkeletonSourceQE31 (f : A) :
    QuasiEquivalence (literalFinSkeletonLiftedCategory31 φ f) (Z2.literal φ f) where
  toEmbedding := literalFinSkeletonLiftedEmbedding31 φ f
  dense Q := ⟨ULift.up (literalFiniteIndexNormalizeFactor31 Q.down),
    literalFinSkeleton_fixedMatch_nonempty31 φ Q⟩

def literalFinSkeletonSourceRoute31 (f : A) :
    Route (literalFinSkeletonLiftedCategory31 φ f) (Z2.literal φ f) :=
  Route.forward (literalFinSkeletonSourceQE31 φ f)

theorem literalFinSkeletonSourceRoute_carries_fixed31 (f : A) (Q : Z2.Label f) :
    (literalFinSkeletonSourceRoute31 φ f).carries (ULift.up (literalFiniteIndexNormalizeFactor31 Q.down)) Q :=
  literalFinSkeleton_fixedMatch_nonempty31 φ Q

#print axioms literalFinSkeletonEmbedding_dense31
#print axioms literalFinSkeletonSourceQE31
#print axioms literalFinSkeletonSourceRoute_carries_fixed31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
