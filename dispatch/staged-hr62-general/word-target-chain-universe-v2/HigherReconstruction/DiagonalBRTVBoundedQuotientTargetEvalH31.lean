import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetEvalDiff31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! The actual target chain map descends in every degree and preserves
the graded composition. Its degree-zero specialization is a genuine
ordinary functor, even before any quasi-faithfulness is supplied. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh CategoryTheory
open PointRecovery.Morita (Table)
open DiagonalClasses (cls exacts onCycles onH onH_cls)
universe u w
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {O : Type w}
variable {T : Table.{u,u+1,w} k O} {obj : BoundedCoh R → O}
variable (G : WordTargetGen31 k K T obj)
variable (hZero : WordTargetZeroComm31 k K G) (hId : WordTargetIdLaw31 k K G)
variable (hMul : WordTargetZeroMul31 k K G) (hE : WordTargetEpsDiff31 k K G)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev wordTargetH31 (A B : BoundedCoh R) (p : ℤ) :
    (nativeWordTable31 k K).Hom A B p →ₗ[k] T.Hom (obj A) (obj B) p :=
  onH (wordTargetChain31 k K G hZero hId hMul hE A B) p

theorem wordTargetH_comp31 {A B C : BoundedCoh R} {p q n : ℤ} (e : p+q=n)
    (y : (nativeWordTable31 k K).Hom B C p) (x : (nativeWordTable31 k K).Hom A B q) :
    wordTargetH31 k K G hZero hId hMul hE A C n
        ((nativeWordTable31 k K).comp e y x) =
      T.comp e (wordTargetH31 k K G hZero hId hMul hE B C p y)
        (wordTargetH31 k K G hZero hId hMul hE A B q x) := by
  obtain ⟨y,rfl⟩ := (exacts ((nativeWordTable31 k K).hom B C) p).mkQ_surjective y
  obtain ⟨x,rfl⟩ := (exacts ((nativeWordTable31 k K).hom A B) q).mkQ_surjective x
  change onH (wordTargetChain31 k K G hZero hId hMul hE A C) n
      (Table.comp (nativeWordTable31 k K) e (cls ((nativeWordTable31 k K).hom B C) p y)
        (cls ((nativeWordTable31 k K).hom A B) q x)) =
    T.comp e
      (onH (wordTargetChain31 k K G hZero hId hMul hE B C) p (cls ((nativeWordTable31 k K).hom B C) p y))
      (onH (wordTargetChain31 k K G hZero hId hMul hE A B) q (cls ((nativeWordTable31 k K).hom A B) q x))
  rw [Table.comp_cls,onH_cls,onH_cls,onH_cls,Table.comp_cls]
  exact congrArg (cls (T.hom (obj A) (obj C)) n)
    (Subtype.ext (wordTargetEval_m31 k K G hMul hId e y.val x.val))

theorem wordTargetH_id31 (A : BoundedCoh R) :
    wordTargetH31 k K G hZero hId hMul hE A A 0 ((nativeWordTable31 k K).ident A) = T.ident (obj A) := by
  unfold Table.ident
  rw [onH_cls]
  exact congrArg (cls (T.hom (obj A) (obj A)) 0)
    (Subtype.ext ((wordTargetEval31_zeroWord k K G A A 0 (idHom A)).trans (hId A)))

def wordTargetHZeroFunctor31 :
    Table.OriginalHZeroObj31 (nativeWordTable31 k K) ⥤ Table.OriginalHZeroObj31 T where
  obj A := ⟨obj A.val⟩
  map {A B} f := wordTargetH31 k K G hZero hId hMul hE A.val B.val 0 f
  map_id A := wordTargetH_id31 k K G hZero hId hMul hE A.val
  map_comp {A B C} f g :=
    wordTargetH_comp31 k K G hZero hId hMul hE (A:=A.val) (B:=B.val) (C:=C.val)
      (zero_add (0:ℤ)) g f

#print axioms wordTargetH_comp31
#print axioms wordTargetH_id31
#print axioms wordTargetHZeroFunctor31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
