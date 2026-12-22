import HROriginalKMNamedA34NativePairWirePullbacks
import HROriginalKMSixCompletedAffineWirePullbacks

/-! Compare the two independently formed affine pullbacks, keeping
the same original pair projection and the same completed contraction
projection. This constructs the canonical completed pair isomorphisms
without any equality between two elaborate tensor quotient types. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34NativePairComparison

open OriginalRatioAmbient.HROriginalKMNamedA34SpecOpens OriginalRatioAmbient.HROriginalKMNamedA34AtlasArrows
open HROriginalKMNamedA34NativePairWirePullbacks HROriginalKMNamedA34CompletedChartPresentations
open HROriginalKMSixCompletedAffineWirePullbacks HROriginalKMSixCompletedGlueTriple HROriginalKMSixCompletedContraction
universe u

private def compareActualAffinePullbacks {P Q X Y Z : Scheme.{u}}
    {p : P ⟶ X} {r : P ⟶ Y} {q : Q ⟶ X} {s : Q ⟶ Y} {a : X ⟶ Z} {b : Y ⟶ Z}
    (h : IsPullback p r a b) (k : IsPullback q s a b) : P ≅ Q where
  hom := k.lift p r h.w
  inv := h.lift q s k.w
  hom_inv_id := by
    apply h.hom_ext
    · rw [Category.assoc, h.lift_fst, k.lift_fst, Category.id_comp]
    · rw [Category.assoc, h.lift_snd, k.lift_snd, Category.id_comp]
  inv_hom_id := by
    apply k.hom_ext
    · rw [Category.assoc, k.lift_fst, h.lift_fst, Category.id_comp]
    · rw [Category.assoc, k.lift_snd, h.lift_snd, Category.id_comp]

private theorem compareActualAffinePullbacks_fst {P Q X Y Z : Scheme.{u}}
    {p : P ⟶ X} {r : P ⟶ Y} {q : Q ⟶ X} {s : Q ⟶ Y} {a : X ⟶ Z} {b : Y ⟶ Z}
    (h : IsPullback p r a b) (k : IsPullback q s a b) :
    (compareActualAffinePullbacks h k).hom ≫ q = p :=
  k.lift_fst p r h.w

private theorem compareActualAffinePullbacks_snd {P Q X Y Z : Scheme.{u}}
    {p : P ⟶ X} {r : P ⟶ Y} {q : Q ⟶ X} {s : Q ⟶ Y} {a : X ⟶ Z} {b : Y ⟶ Z}
    (h : IsPullback p r a b) (k : IsPullback q s a b) :
    (compareActualAffinePullbacks h k).hom ≫ s = r :=
  k.lift_snd p r h.w

variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (hV : A34OldVCompletedPushout c i)

local notation "a₃" => (some (2 : Fin 5))
local notation "a₄" => (some (3 : Fin 5))

def namedA34ActualPair34Iso : namedA34ThirdOverlap c i ≅ completedSixPair K c i.1 i.2 a₃ a₄ :=
  compareActualAffinePullbacks (namedA34NativePair34_overWire c i hV)
    (completedSixPair_overWire_isPullback K c i.1 i.2 a₃ a₄)

def namedA34ActualPair43Iso : namedA34FourthOverlap c i ≅ completedSixPair K c i.1 i.2 a₄ a₃ :=
  compareActualAffinePullbacks (namedA34NativePair43_overWire c i hV)
    (completedSixPair_overWire_isPullback K c i.1 i.2 a₄ a₃)

theorem namedA34ActualPair34Iso_completed :
    (namedA34ActualPair34Iso c i hV).hom ≫ originalSixCompletedPairContraction K c i.1 i.2 a₃ a₄ =
      namedA34NativeThirdPairToCompleted c i :=
  compareActualAffinePullbacks_fst (namedA34NativePair34_overWire c i hV)
    (completedSixPair_overWire_isPullback K c i.1 i.2 a₃ a₄)

theorem namedA34ActualPair43Iso_completed :
    (namedA34ActualPair43Iso c i hV).hom ≫ originalSixCompletedPairContraction K c i.1 i.2 a₄ a₃ =
      namedA34NativeFourthPairToCompleted c i :=
  compareActualAffinePullbacks_fst (namedA34NativePair43_overWire c i hV)
    (completedSixPair_overWire_isPullback K c i.1 i.2 a₄ a₃)

theorem namedA34ActualPair34Iso_old :
    (namedA34ActualPair34Iso c i hV).hom ≫ completedSixPairToOld K c i.1 i.2 a₃ a₄ =
      namedA34ThirdToAtlas c i :=
  compareActualAffinePullbacks_snd (namedA34NativePair34_overWire c i hV)
    (completedSixPair_overWire_isPullback K c i.1 i.2 a₃ a₄)

theorem namedA34ActualPair43Iso_old :
    (namedA34ActualPair43Iso c i hV).hom ≫ completedSixPairToOld K c i.1 i.2 a₄ a₃ =
      namedA34FourthToAtlas c i :=
  compareActualAffinePullbacks_snd (namedA34NativePair43_overWire c i hV)
    (completedSixPair_overWire_isPullback K c i.1 i.2 a₄ a₃)

#print axioms namedA34ActualPair34Iso_completed
#print axioms namedA34ActualPair43Iso_completed
#print axioms namedA34ActualPair34Iso_old
#print axioms namedA34ActualPair43Iso_old

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34NativePairComparison
