import HigherReconstruction.DiagonalBRTVDrinfeldWordJetRawInjective31
import HigherReconstruction.DiagonalBRTVDrinfeldWordCoreRawCover31

/-! The constructed generated core has the literal graded Drinfeld
carrier, with a proved equivalence and the actual base and product reads.
No carrier identification is an input of this construction. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct Classical
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}
variable (Q : ExactDrinfeldFreeModel31.{u,u+1,u+1,u+1} L Acy)

def wordCoreActualCarrierEquiv31 (A B : X) (q : ℤ) :
    literalRawWord31 L Acy A B q ≃ₗ[k] (Q.wordCoreModel31.dg.hom A B).X q :=
  LinearEquiv.ofBijective (Q.wordCoreModel31.literalRawWordEval31 A B q)
    ⟨Q.wordCoreModel31.literalRawWordEval_injective31 A B q,
      Q.wordCoreLiteralRawEval_covers31 A B q⟩

theorem wordCoreActualCarrierEquiv_read31 (A B : X) (q : ℤ) (x : literalRawWord31 L Acy A B q) :
    Q.wordCoreActualCarrierEquiv31 A B q x = Q.wordCoreModel31.literalRawWordEval31 A B q x := rfl

def wordCoreActualLiteralCarrier31 : Q.wordCoreModel31.ActualLiteralCarrierRead31 where
  carrier := Q.wordCoreActualCarrierEquiv31
  base A B q x := Q.wordCoreModel31.literalRawWordEval_in31 A B q 0 x
  step n A B q i x y := by
    simp only [wordCoreActualCarrierEquiv_read31,Q.wordCoreModel31.literalRawWordEval_in31]
    exact Q.wordCoreModel31.literalRawBlockEval_pure31 n A B q i x y

#print axioms wordCoreActualCarrierEquiv31
#print axioms wordCoreActualCarrierEquiv_read31
#print axioms wordCoreActualLiteralCarrier31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
