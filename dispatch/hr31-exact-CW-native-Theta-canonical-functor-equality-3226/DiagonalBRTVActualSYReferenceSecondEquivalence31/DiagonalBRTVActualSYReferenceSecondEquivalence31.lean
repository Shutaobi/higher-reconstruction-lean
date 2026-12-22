import HigherReconstruction.DiagonalBRTVActualSYReferenceBoundedRealization31
import HigherReconstruction.DiagonalBRTVCWOmegaCor93PublishedFibreApplication31
import HigherReconstruction.DiagonalBRTVCWOmegaActualThetaPerfUniqueness31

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

/-- A strict equality of the whole native factorization, not a cast
of each differently presented Hom type. -/
theorem actualSYReferenceSecondFunctor_nativeFac31 :
    (qAc R ⋙ qPerf31 R) ⋙ actualSYReferenceSecondFunctor31 k =
      nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k (R:=R) := by
  calc
    _ = ((qAc R ⋙ qPerf31 R) ⋙ nativeThetaHZeroAfterPerf31 k CW) ⋙
        actualSYHZeroToTable31 k (R:=R) := (Functor.assoc _ _ _).symm
    _ = _ := congrArg (fun F => F ⋙ actualSYHZeroToTable31 k (R:=R))
      (nativeThetaHZero_afterPerf_fac31 k CW)

theorem actualSYReferenceSecondFunctor_coherentFac31 :
    (OriginalCohCat31.stalkFunctor31 R ⋙ (qAc R ⋙ qPerf31 R)) ⋙
      actualSYReferenceSecondFunctor31 k =
    actualSYCoherentProjectionFunctor31 k (R:=R) := by
  calc
    _ = OriginalCohCat31.stalkFunctor31 R ⋙
      ((qAc R ⋙ qPerf31 R) ⋙ actualSYReferenceSecondFunctor31 k) := Functor.assoc _ _ _
    _ = _ := congrArg (fun F => OriginalCohCat31.stalkFunctor31 R ⋙ F)
      (actualSYReferenceSecondFunctor_nativeFac31 k (R:=R))

def actualSYReferenceSecondFunctor_coherentIso31 :
    (OriginalCohCat31.stalkFunctor31 R ⋙ (qAc R ⋙ qPerf31 R)) ⋙
      actualSYReferenceSecondFunctor31 k ≅ actualSYCoherentProjectionFunctor31 k (R:=R) :=
  eqToIso (actualSYReferenceSecondFunctor_coherentFac31 k)

theorem actualSYReferenceSecondFunctor_coherentMap31 {A B : Coh R} (f : A.M →ₗ[R] B.M) :
    HEq (((OriginalCohCat31.stalkFunctor31 R ⋙ (qAc R ⋙ qPerf31 R)) ⋙
      actualSYReferenceSecondFunctor31 k).map
        (show (⟨A⟩ : OriginalCohCat31 R) ⟶ ⟨B⟩ from f))
      ((S).coh.fromMap (M:=A) (N:=B) f) := by
  let f₀ : (⟨A⟩ : OriginalCohCat31 R) ⟶ ⟨B⟩ := f
  exact Functor.hcongr_hom (actualSYReferenceSecondFunctor_coherentFac31 k (R:=R)) f₀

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
#print axioms actualSYReferenceSecondFunctor_nativeFac31
#print axioms actualSYReferenceSecondFunctor_coherentFac31
#print axioms actualSYReferenceSecondFunctor_coherentMap31
#print axioms actualSYReferenceSecondFunctor_isEquivalence31
#print axioms actualSYReferenceSecondEquiv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
