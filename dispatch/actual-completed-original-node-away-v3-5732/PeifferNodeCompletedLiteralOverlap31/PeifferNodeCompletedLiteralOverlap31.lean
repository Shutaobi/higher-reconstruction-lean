import HigherReconstruction.PeifferNodeCompletedLiteralTensorMaps31

/-! Exact original localizations through the canonical algebras
of the already fixed tensor restrictions. No additional concrete
algebra instance is introduced. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u

private def tensorNodeRestrictionAlg31
    (D A B F : Type*) [CommRing D] [CommRing A] [CommRing B] [CommRing F]
    [Algebra D A] [Algebra D B] [Algebra D F] [Algebra A B] [IsScalarTower D A B] :
    Algebra (F ⊗[D] A) (F ⊗[D] B) :=
  (literalTensorNodeRestriction31 D A B F).toRingHom.toAlgebra

private theorem tensorNodeTwoResReciprocal31
    (D A C B F : Type*) [CommRing D] [CommRing A] [CommRing C] [CommRing B] [CommRing F]
    [Algebra D A] [Algebra D C] [Algebra D B] [Algebra D F]
    [Algebra A B] [Algebra C B] [IsScalarTower D A B] [IsScalarTower D C B]
    (a : A) (c : C) (hc : algebraMap A B a * algebraMap C B c = 1) :
    literalTensorNodeRestriction31 D A B F ((1 : F) ⊗ₜ[D] a) *
      literalTensorNodeRestriction31 D C B F ((1 : F) ⊗ₜ[D] c) = 1 := by
  simp only [literalTensorNodeRestriction_tmul31, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    hc, Algebra.TensorProduct.one_def]

variable (k : Type u) [Field k]

/-- The algebra of the literal completed restriction, not a new chart map. -/
def literalCompletedNodeOverlapUAlgebra31 :=
  @tensorNodeRestrictionAlg31 ↥(cone k) ↥(chartU k) (Laurent k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartU k)))
    (inferInstanceAs (CommRing (Laurent k))) (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeUAlgebra31 k) (literalNodeOriginalConeOverlapAlgebra31 k)
    (literalNodeOriginalCompletionAlgebra31 k) (literalNodeOverlapUAlgebra31 k)
    (literalNodeOriginalConeUTower31 k)

/-- The checked generic Away instance, specialized without synthesizing a new
concrete map or a second Formal-algebra action on the same tensor ring. -/
def literalCompletedNodeOverlap_awayU31 :=
  @literalTensorNodeRestriction_away31 ↥(cone k) ↥(chartU k) (Laurent k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartU k)))
    (inferInstanceAs (CommRing (Laurent k))) (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeUAlgebra31 k) (literalNodeOriginalConeOverlapAlgebra31 k)
    (literalNodeOriginalCompletionAlgebra31 k) (literalNodeOverlapUAlgebra31 k)
    (literalNodeOriginalConeUTower31 k)
    (literalNodeTInU31 k) (literalNodeOriginalOverlap_awayU31 k)

/-- The algebra of the literal completed restriction, not a new chart map. -/
def literalCompletedNodeOverlapWAlgebra31 :=
  @tensorNodeRestrictionAlg31 ↥(cone k) ↥(chartW k) (Laurent k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartW k)))
    (inferInstanceAs (CommRing (Laurent k))) (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeWAlgebra31 k) (literalNodeOriginalConeOverlapAlgebra31 k)
    (literalNodeOriginalCompletionAlgebra31 k) (literalNodeOverlapWAlgebra31 k)
    (literalNodeOriginalConeWTower31 k)

/-- The checked generic Away instance, specialized without synthesizing a new
concrete map or a second Formal-algebra action on the same tensor ring. -/
def literalCompletedNodeOverlap_awayW31 :=
  @literalTensorNodeRestriction_away31 ↥(cone k) ↥(chartW k) (Laurent k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartW k)))
    (inferInstanceAs (CommRing (Laurent k))) (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeWAlgebra31 k) (literalNodeOriginalConeOverlapAlgebra31 k)
    (literalNodeOriginalCompletionAlgebra31 k) (literalNodeOverlapWAlgebra31 k)
    (literalNodeOriginalConeWTower31 k)
    (literalNodeJInW31 k) (literalNodeOriginalOverlap_awayW31 k)

def literalCompletedNodeOverlap_reciprocal31 :=
  @tensorNodeTwoResReciprocal31 ↥(cone k) ↥(chartU k) ↥(chartW k) (Laurent k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartU k)))
    (inferInstanceAs (CommRing ↥(chartW k))) (inferInstanceAs (CommRing (Laurent k)))
    (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeUAlgebra31 k) (literalNodeOriginalConeWAlgebra31 k)
    (literalNodeOriginalConeOverlapAlgebra31 k) (literalNodeOriginalCompletionAlgebra31 k)
    (literalNodeOverlapUAlgebra31 k) (literalNodeOverlapWAlgebra31 k)
    (literalNodeOriginalConeUTower31 k) (literalNodeOriginalConeWTower31 k)
    (literalNodeTInU31 k) (literalNodeJInW31 k) (TJ k)

#print axioms literalCompletedNodeOverlap_awayU31
#print axioms literalCompletedNodeOverlap_awayW31
#print axioms literalCompletedNodeOverlap_reciprocal31
end HigherReconstruction.ResidueDual.Node.Cech
end
