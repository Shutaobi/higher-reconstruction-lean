import HigherReconstruction.DiagonalBRTVActualSYReferenceBoundedRealization31
import HigherReconstruction.DiagonalBRTVCWOmegaCor93PublishedFibreApplication31

/-! Use the actual finite Chen–Keller–Wang–Wang comparison to realize
the existing double quotient in the actual reference table, on the
literal zero word of every ordinary coherent map. The comparison
functor is the one already defined by Θ, not a selected arbitrary
equivalence of categories with the same objects. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh StalkBounded
open CWArityRows31 (actualCW73FirstDerivedHomInvariant31)
universe u v
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "S" => actualSYReferenceSingularity31 k (R:=R)
local notation "CW" => actualCW73FirstDerivedHomInvariant31 k (R:=R)

def actualSYReferenceHZeroTagsEquiv31 :
    ActualSYHZeroObj31 k R ≌ Table.OriginalHZeroObj31 (S).model.dg :=
  CategoryTheory.Equivalence.mk (actualSYHZeroToTable31 k (R:=R)) (actualSYHZeroFromTable31 k (R:=R))
    (eqToIso ((actualSYHZeroToFromTable31 k (R:=R)).symm))
    (eqToIso (actualSYHZeroFromToTable31 k (R:=R)))

def actualSYReferenceSecondFunctor31 :
    SecondDerived31 R ⥤ Table.OriginalHZeroObj31 (S).model.dg :=
  nativeThetaHZeroAfterPerf31 k CW ⋙ actualSYHZeroToTable31 k (R:=R)

/-- Use arbitrary bounded labels for the category API. The functor on
the original table simply relabels this very same morphism. -/
def actualSYReferenceSecondNativeMap31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (actualSYTable31 k (R:=R)).Hom A B 0 :=
  (nativeThetaHZeroAfterPerf31 k CW).map ((qPerf31 R).map ((qAc R).map f))

theorem actualSYReferenceSecondFunctor_nativeMap31 {A B : BoundedCoh R} (f : A ⟶ B) :
    HEq ((actualSYReferenceSecondFunctor31 k (R:=R)).map
      ((qPerf31 R).map ((qAc R).map f))) (actualSYReferenceSecondNativeMap31 k f) := by
  rfl

abbrev actualSYReferenceSecond_coherentValue31 {A B : Coh R} (f : A.M →ₗ[R] B.M) :
    (actualSYTable31 k (R:=R)).Hom (object A) (object B) 0 :=
  actualSYReferenceSecondNativeMap31 k (A:=object A) (B:=object B)
    (StalkComplex.morphism (M:=A) (N:=B) f)

theorem actualSYReferenceSecondFunctor_coherentMap31 {A B : Coh R} (f : A.M →ₗ[R] B.M) :
    actualSYReferenceSecond_coherentValue31 k f = (S).coh.fromMap (M:=A) (N:=B) f :=
  nativeThetaHZero_afterPerf_map31 k CW (StalkComplex.morphism (M:=A) (N:=B) f)

theorem actualSYReferenceSecondFunctor_isEquivalence31
    {I : Type v} [Fintype I] [IsLocalRing R] {F : P k I} (s : Fibre k R F)
    (hCW93 : CW93PublishedFiniteStatement31 k R) :
    (actualSYReferenceSecondFunctor31 k (R:=R)).IsEquivalence := by
  let c := nativeCW93PublishedChoice_on_fibre31 s hCW93
  letI : (nativeThetaHZeroAfterPerf31 k CW).IsEquivalence :=
    nativeThetaAfterPerf_of_canonical_CW93_31 k c.reference c.nativeComparison
  change (nativeThetaHZeroAfterPerf31 k CW ⋙ (actualSYReferenceHZeroTagsEquiv31 k).functor).IsEquivalence
  infer_instance

def actualSYReferenceSecondEquiv31
    {I : Type v} [Fintype I] [IsLocalRing R] {F : P k I} (s : Fibre k R F)
    (hCW93 : CW93PublishedFiniteStatement31 k R) :
    SecondDerived31 R ≌ Table.OriginalHZeroObj31 (S).model.dg := by
  letI := actualSYReferenceSecondFunctor_isEquivalence31 k s hCW93
  exact (actualSYReferenceSecondFunctor31 k (R:=R)).asEquivalence

#print axioms actualSYReferenceHZeroTagsEquiv31
#print axioms actualSYReferenceSecondFunctor_nativeMap31
#print axioms actualSYReferenceSecondFunctor_coherentMap31
#print axioms actualSYReferenceSecondFunctor_isEquivalence31
#print axioms actualSYReferenceSecondEquiv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
