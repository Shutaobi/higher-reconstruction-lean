import HigherReconstruction.DiagonalBRTVStrictConeFunctorShiftQuasi31
import HigherReconstruction.DiagonalBRTVTableHomLiftStrictHZero31
import HigherReconstruction.DiagonalEnhancementRoute
import Mathlib.CategoryTheory.Equivalence

/-! The actual strict dg map is a quasi-equivalence once its own
H⁰ functor is an equivalence and the source has actual graded shifts.
The implication is not available for a bare H⁰ functor or a
comparison that only identifies objects. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
open TableHomLift31 (strictConeFunctorHZero31)
open DiagonalClasses (onH)
open DiagonalTower (Quasi)
universe u v w
variable {k : Type u} [Field k] {S T : Type w}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,w} k T} {G : S → T}

theorem StrictConeFunctor31.quasi_of_HZeroEquiv31 (f : StrictConeFunctor31 L M G)
    (hs : L.Shifts) (h : (strictConeFunctorHZero31 f).IsEquivalence) (A B : S) : Quasi (f.map A B) := by
  let J := strictConeFunctorHZero31 f
  letI : J.IsEquivalence := h
  apply f.quasi_of_shifts_and_HZero31 hs _ A B
  intro A B
  change Function.Bijective (J.map (X:=(⟨A⟩ : OriginalHZeroObj31 L)) (Y:=⟨B⟩))
  exact ⟨J.map_injective,J.map_surjective⟩

def StrictConeFunctor31.quasiEquivalence_of_HZeroEquiv31 (f : StrictConeFunctor31 L M G)
    (hs : L.Shifts) (h : (strictConeFunctorHZero31 f).IsEquivalence) :
    Morita.QuasiEquivalence (Morita.Category.mk S L) (Morita.Category.mk T M) where
  toEmbedding :=
    { obj := G
      arrow :=
        { f := f.map
          one := f.unit
          mul := f.comp
          quasi := f.quasi_of_HZeroEquiv31 hs h } }
  dense B := by
    let J := strictConeFunctorHZero31 f
    letI : J.IsEquivalence := h
    let E := J.asEquivalence
    let A := E.inverse.obj (⟨B⟩ : OriginalHZeroObj31 M)
    let i : J.obj A ≅ (⟨B⟩ : OriginalHZeroObj31 M) := E.counitIso.app ⟨B⟩
    have hi : M.Invertible (show M.Hom (G A.val) B 0 from i.hom) :=
      ⟨i.inv,i.hom_inv_id,i.inv_hom_id⟩
    exact ⟨A.val,hi.matching⟩

#print axioms StrictConeFunctor31.quasi_of_HZeroEquiv31
#print axioms StrictConeFunctor31.quasiEquivalence_of_HZeroEquiv31
end HigherReconstruction.PointRecovery.Morita.Table
end
