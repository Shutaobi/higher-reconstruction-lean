import HigherReconstruction.DiagonalBRTVActualSYReferenceSecondEquivalence31
import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralCokerFunctor31

/-! Place the canonical literal cokernel functor in the actual native
Verdier quotient. At each object and every closed arrow the placement
is read at the ordinary cokernel stalk, not just an unspecified equivalence
to a category with the same objects. This core admits only the
chosen functor, its object readback and transport of equivalence.
The ordinary arrow identification is a separately verified obligation,
not inferred from the object readback or assumed implicitly. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh StalkBounded
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (a : Affine F)
variable (hCW : CW93PublishedFiniteStatement31 k R)
set_option maxRecDepth 4300

private abbrev epNativeLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => epNativeLiteralTable31 k F
local notation "S" => actualSYReferenceSingularity31 k (R:=R)
local notation "Fsy" => actualSYReferenceSecondEquiv31 k s hCW
local notation "CokerFun" => actualSYReferenceLiteralCokerFunctor31 k s a

def EPActualCokerIntoNativeSecond31 :
    Table.OriginalHZeroObj31 (ℒ) ⥤ SecondDerived31 R :=
  (CokerFun) ⋙ (Fsy).inverse

abbrev epNativeSecondCokerLabel31 (Q : Z2.Label F) : SecondDerived31 R :=
  (qPerf31 R).obj ((qAc R).obj (object (s.entryCok Q.down)))

def EPActualCokerNativeSecond_objIso31 (Q : Z2.Label F) :
    (EPActualCokerIntoNativeSecond31 k s a hCW).obj ⟨Q⟩ ≅ epNativeSecondCokerLabel31 k s Q :=
  (Fsy).inverse.mapIso
      (((actualSYReferenceSecondFunctor_coherentIso31 k).app ⟨s.entryCok Q.down⟩).symm) ≪≫
    (Fsy).unitIso.symm.app (epNativeSecondCokerLabel31 k s Q)

/-- The exact named EP assertion, at the original actual Verdier quotient.
Application requires regular affine P, the non-zero-divisor Cartier
fibre F, and the actual computed even cokernel. It imposes no extra
compatibility with any independently selected S. -/
theorem actualSYLiteralCoker_isEquivalence_of_nativeEP31
    (hEP : (EPActualCokerIntoNativeSecond31 k s a hCW).IsEquivalence) :
    (CokerFun).IsEquivalence := by
  let C := Fsy
  letI := hEP
  let G := EPActualCokerIntoNativeSecond31 k s a hCW
  letI : (G ⋙ C.functor).IsEquivalence := inferInstance
  have j : G ⋙ C.functor ≅ (CokerFun) :=
    Functor.associator (CokerFun) C.inverse C.functor ≪≫
      Functor.isoWhiskerLeft (CokerFun) C.counitIso ≪≫ Functor.rightUnitor (CokerFun)
  exact Functor.isEquivalence_of_iso j

#print axioms EPActualCokerIntoNativeSecond31
#print axioms EPActualCokerNativeSecond_objIso31
#print axioms actualSYLiteralCoker_isEquivalence_of_nativeEP31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
