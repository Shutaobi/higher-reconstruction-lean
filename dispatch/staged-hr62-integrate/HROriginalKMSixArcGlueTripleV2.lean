import HROriginalKMSixArcTripleNativeTensor
import HROriginalKMSixArcPairSwap
import HROriginalKMSixArcPairNative
import Mathlib.AlgebraicGeometry.Gluing

/-! The *actual* owned first-arc chart family, pair transitions and
native triple cocycle. These are shaped for the original six chart
Scheme.GlueData without assuming its existence. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcGlueTriple

open HROriginalKMSixArcPairPrincipal HROriginalKMSixArcPairSwap HROriginalKMSixArcPairNative
open HROriginalKMSixArcTripleMaps HROriginalKMSixArcTripleNativeTensor HROriginalKMSixOldTripleCocycle
open HROriginalKMPrincipalRingScheme HROriginalKMOriginalArcChartCompletedRings
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (t : K)

abbrev arcSixChart (a : Option (Fin 5)) : Scheme.{u} :=
  Spec (CommRingCat.of (firstArcTensor t (originalSixSurfaceWhole K a)))

abbrev arcSixPair (a b : Option (Fin 5)) : Scheme.{u} :=
  Spec (CommRingCat.of (firstArcTensor t (originalSixSurfacePair K a b)))

abbrev arcSixTriple (a b d : Option (Fin 5)) : Scheme.{u} :=
  Spec (CommRingCat.of (firstArcTensor t (originalSixTripleSurface K a b d)))

def arcSixF (a b : Option (Fin 5)) : arcSixPair K t a b ⟶ arcSixChart K t a :=
  exactSpecMap (originalSixArcPairFstMap K t a b)

theorem arcSixF_open (a b : Option (Fin 5)) : IsOpenImmersion (arcSixF K t a b) :=
  originalSixArcPairFstOpen K t a b

attribute [local instance] arcSixF_open

def arcSixT (a b : Option (Fin 5)) : arcSixPair K t a b ⟶ arcSixPair K t b a :=
  exactSpecMap (originalSixArcPairSwapMap K t a b)

theorem arcSixTripleIsPullback (a b d : Option (Fin 5)) :
    IsPullback (exactSpecMap (originalSixArcTripleTensorLeft K a b d t))
      (exactSpecMap (originalSixArcTripleTensorRight K a b d t))
      (arcSixF K t a b) (arcSixF K t a d) :=
  originalSixArcTripleTensorPullback K a b d t

def arcSixTripleIso (a b d : Option (Fin 5)) :
    arcSixTriple K t a b d ≅ pullback (arcSixF K t a b) (arcSixF K t a d) :=
  (arcSixTripleIsPullback K t a b d).isoPullback

theorem arcSixTripleIso_fst (a b d : Option (Fin 5)) :
    (arcSixTripleIso K t a b d).hom ≫ pullback.fst (arcSixF K t a b) (arcSixF K t a d) =
      exactSpecMap (originalSixArcTripleTensorLeft K a b d t) :=
  (arcSixTripleIsPullback K t a b d).isoPullback_hom_fst

theorem arcSixTripleIso_snd (a b d : Option (Fin 5)) :
    (arcSixTripleIso K t a b d).hom ≫ pullback.snd (arcSixF K t a b) (arcSixF K t a d) =
      exactSpecMap (originalSixArcTripleTensorRight K a b d t) :=
  (arcSixTripleIsPullback K t a b d).isoPullback_hom_snd

def arcSixRawRotate (a b d : Option (Fin 5)) : arcSixTriple K t a b d ⟶ arcSixTriple K t b d a :=
  exactSpecMap (originalSixArcTripleTensorRotate K a b d t)

theorem arcSixRawRotate_fac (a b d : Option (Fin 5)) :
    arcSixRawRotate K t a b d ≫ exactSpecMap (originalSixArcTripleTensorRight K b d a t) =
      exactSpecMap (originalSixArcTripleTensorLeft K a b d t) ≫ arcSixT K t a b := by
  simp only [arcSixRawRotate, arcSixT, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    originalSixArcTripleTensorRotate_fac]

theorem arcSixRawRotate_cocycle (a b d : Option (Fin 5)) :
    arcSixRawRotate K t a b d ≫ arcSixRawRotate K t b d a ≫ arcSixRawRotate K t d a b = 𝟙 _ := by
  simp only [arcSixRawRotate, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    originalSixArcTripleTensorRotate_cocycle, CommRingCat.ofHom_id, Spec.map_id]

def arcSixTripleTransition (a b d : Option (Fin 5)) :
    pullback (arcSixF K t a b) (arcSixF K t a d) ⟶ pullback (arcSixF K t b d) (arcSixF K t b a) :=
  (arcSixTripleIso K t a b d).inv ≫ arcSixRawRotate K t a b d ≫ (arcSixTripleIso K t b d a).hom

theorem arcSixTripleTransition_fac (a b d : Option (Fin 5)) :
    arcSixTripleTransition K t a b d ≫ pullback.snd (arcSixF K t b d) (arcSixF K t b a) =
      pullback.fst (arcSixF K t a b) (arcSixF K t a d) ≫ arcSixT K t a b := by
  calc
    _ = (arcSixTripleIso K t a b d).inv ≫ arcSixRawRotate K t a b d ≫
          exactSpecMap (originalSixArcTripleTensorRight K b d a t) := by
      simp only [arcSixTripleTransition, Category.assoc, arcSixTripleIso_snd]
    _ = (arcSixTripleIso K t a b d).inv ≫ exactSpecMap (originalSixArcTripleTensorLeft K a b d t) ≫ arcSixT K t a b :=
      congrArg (fun v => (arcSixTripleIso K t a b d).inv ≫ v) (arcSixRawRotate_fac K t a b d)
    _ = _ := by
      rw [← arcSixTripleIso_fst K t a b d]
      simp

theorem arcSixTripleTransition_cocycle (a b d : Option (Fin 5)) :
    arcSixTripleTransition K t a b d ≫ arcSixTripleTransition K t b d a ≫
      arcSixTripleTransition K t d a b = 𝟙 _ := by
  calc
    _ = (arcSixTripleIso K t a b d).inv ≫
          (arcSixRawRotate K t a b d ≫ arcSixRawRotate K t b d a ≫ arcSixRawRotate K t d a b) ≫
          (arcSixTripleIso K t a b d).hom := by
      simp only [arcSixTripleTransition, Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by rw [arcSixRawRotate_cocycle]; simp

#print axioms arcSixTripleIso_fst
#print axioms arcSixTripleIso_snd
#print axioms arcSixTripleTransition_fac
#print axioms arcSixTripleTransition_cocycle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcGlueTriple
