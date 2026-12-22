import HigherReconstruction.HR67SameFOriginalReducedClosedFibreBasicWindowsCover
import HigherReconstruction.HR67SameFOriginalClosedFibreBasicPairReductionLegs

/-! The actual pullback of the ordinary pair over the reduction of its
left chart. Every original reduced basic window lifts to this very V_ab
using the verified reduction square. The right read below lands in the
ordinary right chart; it does not assert a descended right-vertex arrow. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b : Fin (nativeSameFFiniteAffineSize X))

local instance nativeSameFLeftReducedPairChartCommRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

abbrev nativeSameFOriginalReducedClosedFibrePairVertex : Scheme.{u} :=
  Spec (CommRingCat.of (NativeSameFReducedClosedFibreChartRing f (nativeSameFFiniteAffineOpen X a)))

abbrev nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary :
    nativeSameFOriginalReducedClosedFibrePairVertex f a ⟶
      (nativeSameFOriginalClosedFibreAtlasData f).chart a :=
  Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f (nativeSameFFiniteAffineOpen X a)))

abbrev nativeSameFOriginalLeftReducedClosedFibrePair : Scheme.{u} :=
  pullback (nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f a)
    (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a b)

abbrev nativeSameFOriginalLeftReducedClosedFibrePair_left :
    nativeSameFOriginalLeftReducedClosedFibrePair f a b ⟶
      nativeSameFOriginalReducedClosedFibrePairVertex f a :=
  pullback.fst (nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f a)
    (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a b)

abbrev nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary :
    nativeSameFOriginalLeftReducedClosedFibrePair f a b ⟶
      newPair (nativeSameFOriginalClosedFibreAtlasData f) a b :=
  pullback.snd (nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f a)
    (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a b)

theorem nativeSameFOriginalLeftReducedClosedFibrePair_cartesian :
    IsPullback (nativeSameFOriginalLeftReducedClosedFibrePair_left f a b)
      (nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b)
      (nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f a)
      (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a b) :=
  IsPullback.of_hasPullback _ _

theorem nativeSameFOriginalLeftReducedClosedFibrePair_left_open :
    IsOpenImmersion (nativeSameFOriginalLeftReducedClosedFibrePair_left f a b) :=
  inferInstance

variable (t : nativeSameFFiniteOldPairBasicIndex X a b)

abbrev nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftVertex :
    Spec (CommRingCat.of (NativeSameFReducedClosedFibreChartRing f
      (nativeSameFFiniteOldPairBasicOpen X a b t))) ⟶
      nativeSameFOriginalReducedClosedFibrePairVertex f a :=
  Spec.map (CommRingCat.ofHom (nativeSameFReducedClosedFibreFaceRead f
    (nativeSameFFiniteAffineOpen X a) (nativeSameFFiniteOldPairBasicOpen X a b t)
    (nativeSameFFiniteOldPairBasicOpen_le_left X a b t)))

abbrev nativeSameFOriginalReducedClosedFibreBasicIndex_toRightVertex :
    Spec (CommRingCat.of (NativeSameFReducedClosedFibreChartRing f
      (nativeSameFFiniteOldPairBasicOpen X a b t))) ⟶
      nativeSameFOriginalReducedClosedFibrePairVertex f b :=
  Spec.map (CommRingCat.ofHom (nativeSameFReducedClosedFibreFaceRead f
    (nativeSameFFiniteAffineOpen X b) (nativeSameFFiniteOldPairBasicOpen X a b t)
    (nativeSameFFiniteOldPairBasicOpen_le_right X a b t)))

def nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftReducedPair :
    Spec (CommRingCat.of (NativeSameFReducedClosedFibreChartRing f
      (nativeSameFFiniteOldPairBasicOpen X a b t))) ⟶
      nativeSameFOriginalLeftReducedClosedFibrePair f a b :=
  pullback.lift
    (nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftVertex f a b t)
    (nativeSameFOriginalReducedClosedFibreBasicIndex_toPair f a b t)
    (nativeSameFOriginalClosedFibreBasicIndex_reduction_left f a b t).symm

theorem nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftReducedPair_left :
    nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftReducedPair f a b t ≫
        nativeSameFOriginalLeftReducedClosedFibrePair_left f a b =
      nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftVertex f a b t :=
  pullback.lift_fst _ _ _

theorem nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftReducedPair_toOrdinary :
    nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftReducedPair f a b t ≫
        nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b =
      nativeSameFOriginalReducedClosedFibreBasicIndex_toPair f a b t :=
  pullback.lift_snd _ _ _

theorem nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftReducedPair_right_read :
    (nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftReducedPair f a b t ≫
        nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b) ≫
          newPairRight (nativeSameFOriginalClosedFibreAtlasData f) a b =
      nativeSameFOriginalReducedClosedFibreBasicIndex_toRightVertex f a b t ≫
        nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f b := by
  rw [nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftReducedPair_toOrdinary f a b t]
  exact nativeSameFOriginalClosedFibreBasicIndex_reduction_right f a b t

#print axioms nativeSameFOriginalLeftReducedClosedFibrePair_cartesian
#print axioms nativeSameFOriginalLeftReducedClosedFibrePair_left_open
#print axioms nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftReducedPair_left
#print axioms nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftReducedPair_toOrdinary
#print axioms nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftReducedPair_right_read
end HigherReconstruction.D5ActualAffine
end
