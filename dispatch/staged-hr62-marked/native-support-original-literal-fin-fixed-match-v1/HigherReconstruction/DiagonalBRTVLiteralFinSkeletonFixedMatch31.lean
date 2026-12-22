import HigherReconstruction.DiagonalBRTVLiteralFinSkeletonStrictInverse31
import HigherReconstruction.DiagonalEnhancementAction

/-! The actual Table.Match on the fixed *same normalized label*,
with the original two literal permutation cycles as its arrows.
This is not a choice from merely existential object coverage. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
open DiagonalClasses (cls)
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] {f : A} (φ : k →+* A)
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 150000
private abbrev literalFinFixedMatchTable31 (φ : k →+* A) (f : A) :=
  (Z2.literal φ f).dg
local notation "ℒ" => literalFinFixedMatchTable31 φ f

private theorem literalFinFixedMatch_comp_of_strict31 {Q U : Z2.Label f}
    (a : (ℒ).ZMap Q U 0) (b : (ℒ).ZMap U Q 0)
    (h : (ℒ).m (zero_add (0:ℤ)) b.val a.val = (ℒ).id Q) :
    (ℒ).comp (zero_add (0:ℤ)) (Table.degreeZero b) (Table.degreeZero a) = (ℒ).ident Q := by
  have e : (ℒ).zcomp (zero_add (0:ℤ)) b a = ⟨(ℒ).id Q,(ℒ).closed Q⟩ := Subtype.ext h
  exact ((ℒ).comp_cls (zero_add (0:ℤ)) b a).trans (congrArg (cls ((ℒ).hom Q Q) 0) e)

def literalFinSkeleton_fixedMatch31 (Q : Z2.Label f) :
    (ℒ).Match (literalFiniteIndexSkeletonLabel31 (literalFiniteIndexNormalizeFactor31 Q.down)) Q :=
  ⟨literalFinSkeletonBackwardZMap31 φ Q,literalFinSkeletonForwardZMap31 φ Q,
    literalFinFixedMatch_comp_of_strict31 φ (literalFinSkeletonBackwardZMap31 φ Q)
      (literalFinSkeletonForwardZMap31 φ Q) (literalFinSkeleton_rightInv31 φ Q),
    literalFinFixedMatch_comp_of_strict31 φ (literalFinSkeletonForwardZMap31 φ Q)
      (literalFinSkeletonBackwardZMap31 φ Q) (literalFinSkeleton_leftInv31 φ Q)⟩

theorem literalFinSkeleton_fixedMatch_forwardRead31 (Q : Z2.Label f) :
    (literalFinSkeleton_fixedMatch31 φ Q).f = literalFinSkeletonBackwardZMap31 φ Q := rfl

theorem literalFinSkeleton_fixedMatch_backwardRead31 (Q : Z2.Label f) :
    (literalFinSkeleton_fixedMatch31 φ Q).g = literalFinSkeletonForwardZMap31 φ Q := rfl

theorem literalFinSkeleton_fixedMatch_nonempty31 (Q : Z2.Label f) :
    Nonempty ((ℒ).Match
      (literalFiniteIndexSkeletonLabel31 (literalFiniteIndexNormalizeFactor31 Q.down)) Q) :=
  ⟨literalFinSkeleton_fixedMatch31 φ Q⟩

#print axioms literalFinSkeleton_fixedMatch31
#print axioms literalFinSkeleton_fixedMatch_forwardRead31
#print axioms literalFinSkeleton_fixedMatch_backwardRead31
#print axioms literalFinSkeleton_fixedMatch_nonempty31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
