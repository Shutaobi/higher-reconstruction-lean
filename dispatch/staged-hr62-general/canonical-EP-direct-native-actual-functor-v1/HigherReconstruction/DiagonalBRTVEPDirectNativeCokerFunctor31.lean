import HigherReconstruction.DiagonalBRTVEPDirectNativeCokerData31
import HigherReconstruction.DiagonalBRTVActualEPCokerNativeVerdierCore31

/-! The literal cokernel functor into the *actual* native derived /
perfect quotient, constructed by projecting the actual stalk of the
induced cokernel morphism. Its H⁰ laws and exact closed-matrix
readback are reflected by the same faithful canonical Θ. The only
E/P input is equivalence of this specified functor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh
universe u v w a b c

private def epBackIso_from_forwardIso31 {A : Type u} {C : Type v} {D : Type w}
    [Category.{a} A] [Category.{b} C] [Category.{c} D] (E : C ≌ D)
    (G : A ⥤ C) (K : A ⥤ D) (j : G ⋙ E.functor ≅ K) :
    G ≅ K ⋙ E.inverse :=
  (Functor.rightUnitor G).symm ≪≫
    Functor.isoWhiskerLeft G E.unitIso ≪≫
    (Functor.associator G E.functor E.inverse).symm ≪≫
    Functor.isoWhiskerRight j E.inverse

variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (a : Affine F)
variable (hCW : CW93PublishedFiniteStatement31 k R)
set_option maxRecDepth 4300

private abbrev epDirectFunctorLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => epDirectFunctorLiteralTable31 k F
local notation "S" => actualSYReferenceSingularity31 k (R:=R)
local notation "Θ" => actualSYReferenceSecondFunctor31 k (R:=R)
local notation "Sigma" => actualSYReferenceLiteralCokerFunctor31 k s a

def EPActualDirectNativeCoker31 :
    Table.OriginalHZeroObj31 (ℒ) ⥤ SecondDerived31 R := by
  letI : (Θ).IsEquivalence := actualSYReferenceSecondFunctor_isEquivalence31 k s hCW
  exact epFaithfulArrowLift31 (Θ) (Sigma) (epDirectCokerNativeObj31 k s)
    (fun f => epDirectCokerNativeHom31 k s f) (epDirectCokerStudyIso31 k s a)
    (fun f => epDirectCokerNativeHom_square31 k s a f)

def EPActualDirectNativeCoker_SameSY31 :
    EPActualDirectNativeCoker31 k s a hCW ⋙ (Θ) ≅ (Sigma) := by
  letI : (Θ).IsEquivalence := actualSYReferenceSecondFunctor_isEquivalence31 k s hCW
  exact epFaithfulArrowLift_iso31 (Θ) (Sigma) (epDirectCokerNativeObj31 k s)
    (fun f => epDirectCokerNativeHom31 k s f) (epDirectCokerStudyIso31 k s a)
    (fun f => epDirectCokerNativeHom_square31 k s a f)

/-- The entire direct functor is the one of the already verified
inverse-placement core, by a named natural isomorphism rather than
unfolding the inverse map on individual literal representatives. -/
def EPActualDirectNativeCoker_sameInversePlacement31 :
    EPActualDirectNativeCoker31 k s a hCW ≅ EPActualCokerIntoNativeSecond31 k s a hCW :=
  epBackIso_from_forwardIso31 (actualSYReferenceSecondEquiv31 k s hCW)
    (EPActualDirectNativeCoker31 k s a hCW) (Sigma) (EPActualDirectNativeCoker_SameSY31 k s a hCW)

theorem EPActualDirectNativeCoker_closedRead31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    (EPActualDirectNativeCoker31 k s a hCW).map
        (show (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨T⟩ from Table.degreeZero x) =
      typedLiteralNativeCokerMap31 k s x := by
  letI : (Θ).IsEquivalence := actualSYReferenceSecondFunctor_isEquivalence31 k s hCW
  exact epFaithfulArrowLift_readSame31 (Θ) (Sigma) (epDirectCokerNativeObj31 k s)
    (fun f => epDirectCokerNativeHom31 k s f) (epDirectCokerStudyIso31 k s a)
    (fun f => epDirectCokerNativeHom_square31 k s a f)
    (Table.degreeZero x) (typedLiteralNativeCokerMap31 k s x)
    (epDirectCokerRepresentativeSquare31 k s a x)

/-- The exact named EP input, itself on the genuine direct quotient
functor. Do not replace it by an independent functor with the same
target, nor treat it as a proof on an arbitrary old projection. -/
theorem actualSYLiteralCoker_isEquivalence_of_directEP31
    (hEP : (EPActualDirectNativeCoker31 k s a hCW).IsEquivalence) :
    (Sigma).IsEquivalence := by
  letI := hEP
  letI : (Θ).IsEquivalence := actualSYReferenceSecondFunctor_isEquivalence31 k s hCW
  letI : (EPActualDirectNativeCoker31 k s a hCW ⋙ (Θ)).IsEquivalence := inferInstance
  exact Functor.isEquivalence_of_iso (EPActualDirectNativeCoker_SameSY31 k s a hCW)

#print axioms EPActualDirectNativeCoker31
#print axioms EPActualDirectNativeCoker_SameSY31
#print axioms EPActualDirectNativeCoker_sameInversePlacement31
#print axioms EPActualDirectNativeCoker_closedRead31
#print axioms actualSYLiteralCoker_isEquivalence_of_directEP31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
