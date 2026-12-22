import HigherReconstruction.DiagonalBRTVTableHomLiftClosedZeroConeTransport31
import HigherReconstruction.DiagonalBRTVMorphismPropertyMapInverseImageOnto31
import HigherReconstruction.DiagonalBRTVDrinfeld34RepresentedConeIso31

/-! Package the strict closed representatives and the actual cone test.
The pointwise inverse-image calculation and image of that inverse image
are checked abstractly. Specializations need not elaborate a concrete
native nested functor map, even when proving the whole property law. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {S : Type (u+1)}

structure StrictClosedZeroConeImageDatum31 (C : Type v) [CategoryTheory.Category.{w} C]
    (L : Table.{u,u,u+1} k S) (Mark : S → Prop) where
  label : C → S
  z : ∀ {A B : C}, (A ⟶ B) → L.ZMap (label A) (label B) 0
  unitZ : ∀ A : C, z (𝟙 A) = ⟨L.id (label A),L.closed (label A)⟩
  compZ : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
    z (f ≫ g) = L.zcomp (zero_add (0:ℤ)) (z g) (z f)
  W : MorphismProperty C
  test : ∀ {A B : C} (g : A ⟶ B),
    (∃ Z : S, (liftTable L).ConeOverClass31
      (liftHZeroEquiv31 L (label A) (label B) (Table.degreeZero (z g))) Z ∧ Mark Z) ↔ W g

namespace StrictClosedZeroConeImageDatum31
variable {C : Type v} [CategoryTheory.Category.{w} C]
variable {L : Table.{u,u,u+1} k S} {Mark : S → Prop}
variable (D : StrictClosedZeroConeImageDatum31 C L Mark)

def projection31 : C ⥤ Table.OriginalHZeroObj31 L :=
  Table.originalFunctor_of_strictClosedZero31 L D.label D.z D.unitZ D.compZ

theorem strictPreimage_eq31 :
    ((Table.drinfeld34RepresentedConeFamily31 (liftTable L) Mark).inverseImage
      (liftTableHZeroUp31 L)).inverseImage D.projection31 = D.W :=
  MorphismProperty.ext _ _ (fun {A B} g =>
    liftedRepresentedFamily_ofStrictClosedZero_transport31
      L Mark D.label D.z D.unitZ D.compZ g (D.W g) (D.test (A:=A) (B:=B) g))

theorem representedPullback_eq_image31
    (J : C ⥤ Table.OriginalHZeroObj31 L) (W : MorphismProperty C)
    (eJ : D.projection31 = J) (eW : D.W = W)
    (hObj : Function.Surjective J.obj)
    (hMap : ∀ A B : C, Function.Surjective (J.map : (A ⟶ B) → (J.obj A ⟶ J.obj B))) :
    (Table.drinfeld34RepresentedConeFamily31 (liftTable L) Mark).inverseImage
      (liftTableHZeroUp31 L) = W.map J := by
  subst J
  subst W
  let T := Table.drinfeld34RepresentedConeFamily31 (liftTable L) Mark
  let U := liftTableHZeroUp31 L
  let V := T.inverseImage U
  letI : T.RespectsIso := Table.drinfeld34RepresentedCone_respectsIso31 _ _
  letI : V.RespectsIso := MorphismProperty.RespectsIso.inverseImage T U
  have hs : V.inverseImage D.projection31 = D.W := D.strictPreimage_eq31
  change V = D.W.map D.projection31
  calc
    V = (V.inverseImage D.projection31).map D.projection31 :=
      (originalMorphismProperty_map_inverseImage_of_onto31 D.projection31 V hObj hMap).symm
    _ = D.W.map D.projection31 :=
      congrArg (fun P : MorphismProperty C => P.map D.projection31) hs

#print axioms projection31
#print axioms strictPreimage_eq31
#print axioms representedPullback_eq_image31
end StrictClosedZeroConeImageDatum31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
