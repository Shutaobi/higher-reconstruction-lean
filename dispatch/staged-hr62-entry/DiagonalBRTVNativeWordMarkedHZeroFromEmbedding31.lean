import HigherReconstruction.DiagonalBRTVNativeWordTableHZeroComparison31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroEmbedding31
import HigherReconstruction.DiagonalBRTVTableHomLiftHZero31

/-! A genuine dg embedding into the hom-lift of the chosen original
table induces its ordinary marked comparison from the actual native
Word category. Its action on a zero word is read from the given
chain map. Constructing the actual marked embedding remains separate. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory BoundedCoh PointRecovery PointRecovery.Morita
open TableHomLift31 DiagonalClasses (cls onH)
universe u w
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {O : Type w} (T : Table.{u,u,w} k O)
variable (E : (nativeWordTable31 k K).Embedding (liftTable T))

def nativeWordToOriginalHZero31 : WordHZeroObj31 k K ⥤ Table.OriginalHZeroObj31 T :=
  (nativeWordStandardHZeroFunctor31 k K ⋙ Table.originalHZeroEmbeddingFunctor31 E) ⋙
    liftTableHZeroDown31 T

theorem nativeWordToOriginalHZero31_class {A B : BoundedCoh R} (x : wordCycles0_31 k K A B) :
    (nativeWordToOriginalHZero31 k K T E).map
      (show (⟨A⟩ : WordHZeroObj31 k K) ⟶ (⟨B⟩ : WordHZeroObj31 k K) from
        wordHZeroClass31 k K A B x) =
      (liftHZeroEquiv31 T (E.obj A) (E.obj B)).symm
        (onH (E.arrow.f A B) 0 (cls (nativeWordCochain31 k K A B) 0 x)) := by
  change (liftHZeroEquiv31 T (E.obj A) (E.obj B)).symm
      (E.mapH A B (nativeWordStandardHZeroEquiv31 k K A B (wordHZeroClass31 k K A B x))) = _
  rw [nativeWordStandardHZeroEquiv31_class]
  rfl

theorem nativeWordToOriginalHZero31_zeroWord {A B : BoundedCoh R}
    (f : Homogeneous A B 0) (hf : delta 0 f = 0) :
    (nativeWordToOriginalHZero31 k K T E).map
      (show (⟨A⟩ : WordHZeroObj31 k K) ⟶ (⟨B⟩ : WordHZeroObj31 k K) from
        wordHZeroClass31 k K A B (wordZeroCycle31 k K f hf)) =
      (liftHZeroEquiv31 T (E.obj A) (E.obj B)).symm
        (onH (E.arrow.f A B) 0 (cls (nativeWordCochain31 k K A B) 0 (wordZeroCycle31 k K f hf))) :=
  nativeWordToOriginalHZero31_class k K T E (wordZeroCycle31 k K f hf)

#print axioms nativeWordToOriginalHZero31
#print axioms nativeWordToOriginalHZero31_class
#print axioms nativeWordToOriginalHZero31_zeroWord
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
