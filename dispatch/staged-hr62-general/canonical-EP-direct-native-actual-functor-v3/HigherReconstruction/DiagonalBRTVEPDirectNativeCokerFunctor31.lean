import HigherReconstruction.DiagonalBRTVEPDirectNativeCokerCoherentData31
import HigherReconstruction.DiagonalBRTVActualEPCokerNativeVerdierCore31

/-! Literal cokernel, directly into the original native quotient.
Closed maps have the actual ordinary coker readback by the generic
structured faithful lift. No computed inverse determines the map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh
universe u v w a b c

private def epBackIso_from_forwardIso31 {A : Type u} {C : Type v} {D : Type w}
    [Category.{a} A] [Category.{b} C] [Category.{c} D] (E : C ≌ D)
    (G : A ⥤ C) (K : A ⥤ D) (j : G ⋙ E.functor ≅ K) :
    G ≅ K ⋙ E.inverse :=
  (Functor.rightUnitor G).symm ≪≫ Functor.isoWhiskerLeft G E.unitIso ≪≫
    (Functor.associator G E.functor E.inverse).symm ≪≫ Functor.isoWhiskerRight j E.inverse

variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (a : Affine F)
variable (hCW : CW93PublishedFiniteStatement31 k R)
set_option maxRecDepth 4300

private abbrev epStructuredDirectLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => epStructuredDirectLiteralTable31 k F
local notation "Θ" => actualSYReferenceSecondFunctor31 k (R:=R)
local notation "Sigma" => actualSYReferenceLiteralCokerFunctor31 k s a
local notation "data" => epDirectCokerCoherentData31 k s a

def EPActualDirectNativeCoker31 :
    Table.OriginalHZeroObj31 (ℒ) ⥤ SecondDerived31 R := by
  letI : (Θ).IsEquivalence := actualSYReferenceSecondFunctor_isEquivalence31 k s hCW
  exact epCoherentRepresentativeLift31 (data) (typedCoherentSecond31 R) (Θ)
    (actualSYReferenceSecondFunctor_coherentIso31 k)

def EPActualDirectNativeCoker_SameSY31 :
    EPActualDirectNativeCoker31 k s a hCW ⋙ (Θ) ≅ (Sigma) := by
  letI : (Θ).IsEquivalence := actualSYReferenceSecondFunctor_isEquivalence31 k s hCW
  exact epCoherentRepresentativeLift_iso31 (data) (typedCoherentSecond31 R) (Θ)
    (actualSYReferenceSecondFunctor_coherentIso31 k)

def EPActualDirectNativeCoker_sameInversePlacement31 :
    EPActualDirectNativeCoker31 k s a hCW ≅ EPActualCokerIntoNativeSecond31 k s a hCW :=
  epBackIso_from_forwardIso31 (actualSYReferenceSecondEquiv31 k s hCW)
    (EPActualDirectNativeCoker31 k s a hCW) (Sigma) (EPActualDirectNativeCoker_SameSY31 k s a hCW)

/-- The representative and its class are the underlying data fields;
the generic lemma displays the exact composite of the ordinary arrow
with the two localization functors. -/
theorem EPActualDirectNativeCoker_closedRead31 {X Y : Table.OriginalHZeroObj31 (ℒ)}
    (f : X ⟶ Y) (x : (data).reps X Y) (hx : (data).cls x = f) :=
  letI : (Θ).IsEquivalence := actualSYReferenceSecondFunctor_isEquivalence31 k s hCW
  epCoherentRepresentativeLift_read31 (data) (typedCoherentSecond31 R) (Θ)
    (actualSYReferenceSecondFunctor_coherentIso31 k) f x hx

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
