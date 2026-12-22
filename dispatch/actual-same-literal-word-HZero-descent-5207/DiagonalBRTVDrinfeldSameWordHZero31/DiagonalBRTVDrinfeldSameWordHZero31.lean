import HigherReconstruction.DiagonalBRTVDrinfeldGeneratedWordIso31
import HigherReconstruction.DiagonalBRTVStrictConeFunctorHZeroComp31
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-! The termwise strict comparison of the two same-word models gives
an ordinary equivalence and the same original quotient-arrow square.
This does not presume that either given model satisfies a named
Verdier localization theorem. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open CategoryTheory
open DiagonalClasses (onH_bij)
universe u v w
variable {k : Type u} [Field k] {X : Type w}
variable {L : Table.{u,v,w} k X} {Acy : X → Prop}
variable {A B : ExactDrinfeldFreeModel31 L Acy}

abbrev originalWordIngressHZero31 (Q : ExactDrinfeldFreeModel31 L Acy) :
    OriginalHZeroObj31 L ⥤ OriginalHZeroObj31 Q.dg :=
  closedHZeroReadbackFunctor31 Q.ingress.toCohsDgReadback31.toClosedHZeroReadback31

abbrev StrictWordIso31.originalWordHZeroForward31 (e : StrictWordIso31 A B) :
    OriginalHZeroObj31 A.dg ⥤ OriginalHZeroObj31 B.dg :=
  closedHZeroReadbackFunctor31 e.forward.extension.toCohsDgReadback31.toClosedHZeroReadback31

def StrictWordIso31.originalWordHZeroIngressSquare31 (e : StrictWordIso31 A B) :
    originalWordIngressHZero31 A ⋙ e.originalWordHZeroForward31 ≅ originalWordIngressHZero31 B :=
  strictConeFunctorHZeroCompIso31 A.ingress e.forward.extension B.ingress e.forward.onSource

theorem StrictWordIso31.originalWordHZero_isEquivalence31 (e : StrictWordIso31 A B) :
    e.originalWordHZeroForward31.IsEquivalence := by
  let F := e.originalWordHZeroForward31
  have hFull : F.Full :=
    { map_surjective := fun {U V} =>
      (onH_bij (e.forward.extension.map U.val V.val) (e.forwardArrow31.quasi U.val V.val) 0).2 }
  have hFaithful : F.Faithful :=
    { map_injective := fun {U V} =>
      (onH_bij (e.forward.extension.map U.val V.val) (e.forwardArrow31.quasi U.val V.val) 0).1 }
  have hEss : F.EssSurj := by
    constructor
    intro U
    exact ⟨⟨U.val⟩,⟨Iso.refl _⟩⟩
  exact {full := hFull, faithful := hFaithful, essSurj := hEss}

#print axioms StrictWordIso31.originalWordHZeroIngressSquare31
#print axioms StrictWordIso31.originalWordHZero_isEquivalence31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
