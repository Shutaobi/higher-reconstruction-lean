import HigherReconstruction.DiagonalBRTVActualSYReferenceSecondEquivalence31
import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralCokerFunctor31

/-! Place the canonical literal cokernel functor in the actual native
Verdier quotient. At each object and every closed arrow the placement
is the ordinary cokernel stalk, not just an unspecified equivalence
to a category with the same objects. Thus the precise EP Theorem 2.7
input is on the bounded-derived/perfect quotient of its publication.
Its transfer to the actual SY Σ introduces no additional comparison. -/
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

private abbrev epNativeSecondCokerMap31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    epNativeSecondCokerLabel31 k s Q ⟶ epNativeSecondCokerLabel31 k s T :=
  (qPerf31 R).map ((qAc R).map ((OriginalCohCat31.stalkFunctor31 R).map
    (show (⟨s.entryCok Q.down⟩ : OriginalCohCat31 R) ⟶ ⟨s.entryCok T.down⟩
      from s.onLiteralClosedCoker31 x)))

set_option maxHeartbeats 520000 in
theorem EPActualCokerNativeSecond_naturality31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    (EPActualCokerIntoNativeSecond31 k s a hCW).map
        (show (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨T⟩ from Table.degreeZero x) ≫
      (EPActualCokerNativeSecond_objIso31 k s a hCW T).hom =
    (EPActualCokerNativeSecond_objIso31 k s a hCW Q).hom ≫
      epNativeSecondCokerMap31 k s x := by
  let C := Fsy
  let j := actualSYReferenceSecondFunctor_coherentIso31 k (R:=R)
  let f₀ : (⟨s.entryCok Q.down⟩ : OriginalCohCat31 R) ⟶ ⟨s.entryCok T.down⟩ :=
    s.onLiteralClosedCoker31 x
  let f := epNativeSecondCokerMap31 k s x
  let xx : (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨T⟩ := Table.degreeZero x
  let g := (CokerFun).map xx
  let uQ := C.unitIso.inv.app (epNativeSecondCokerLabel31 k s Q)
  let uT := C.unitIso.inv.app (epNativeSecondCokerLabel31 k s T)
  let jQ := j.inv.app ⟨s.entryCok Q.down⟩
  let jT := j.inv.app ⟨s.entryCok T.down⟩
  have hread : g = (actualSYCoherentProjectionFunctor31 k).map f₀ :=
    actualSYReferenceLiteralCokerFunctor_read31 k s a x
  have hh : g ≫ jT = jQ ≫ C.functor.map f :=
    (congrArg (fun v : (CokerFun).obj ⟨Q⟩ ⟶ (CokerFun).obj ⟨T⟩ => v ≫ jT) hread).trans
      (j.inv.naturality f₀)
  have hu : C.inverse.map (C.functor.map f) ≫ uT = uQ ≫ f := C.unitIso.inv.naturality f
  change C.inverse.map g ≫ (C.inverse.map jT ≫ uT) =
    (C.inverse.map jQ ≫ uQ) ≫ f
  calc
    _ = (C.inverse.map g ≫ C.inverse.map jT) ≫ uT := (Category.assoc _ _ _).symm
    _ = (C.inverse.map jQ ≫ C.inverse.map (C.functor.map f)) ≫ uT := by
      rw [← C.inverse.map_comp, hh, C.inverse.map_comp]
    _ = C.inverse.map jQ ≫ (C.inverse.map (C.functor.map f) ≫ uT) := Category.assoc _ _ _
    _ = C.inverse.map jQ ≫ (uQ ≫ f) := congrArg (fun z => C.inverse.map jQ ≫ z) hu
    _ = _ := (Category.assoc _ _ _).symm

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
#print axioms EPActualCokerNativeSecond_naturality31
#print axioms actualSYLiteralCoker_isEquivalence_of_nativeEP31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
