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
  Equivalence.mk (actualSYHZeroToTable31 k) (actualSYHZeroFromTable31 k)
    (eqToIso ((actualSYHZeroToFromTable31 k (R:=R)).symm))
    (eqToIso (actualSYHZeroFromToTable31 k (R:=R)))

def actualSYReferenceSecondFunctor31 :
    SecondDerived31 R ⥤ Table.OriginalHZeroObj31 (S).model.dg :=
  nativeThetaHZeroAfterPerf31 k CW ⋙ (actualSYReferenceHZeroTagsEquiv31 k).functor

theorem actualSYReferenceSecondFunctor_coherentMap31 {A B : Coh R} (f : A.M →ₗ[R] B.M) :
    (actualSYReferenceSecondFunctor31 k).map
      ((qPerf31 R).map ((qAc R).map (StalkComplex.morphism (M:=A) (N:=B) f))) =
    (S).coh.fromMap (M:=A) (N:=B) f :=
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
#print axioms actualSYReferenceSecondFunctor_coherentMap31
#print axioms actualSYReferenceSecondFunctor_isEquivalence31
#print axioms actualSYReferenceSecondEquiv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
