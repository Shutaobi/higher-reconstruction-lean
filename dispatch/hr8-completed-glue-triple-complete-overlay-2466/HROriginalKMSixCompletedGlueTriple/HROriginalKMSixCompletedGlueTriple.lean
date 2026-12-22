import HROriginalKMSixCompletedTripleNativeTensor
import HROriginalKMSixCompletedPairSwap
import HROriginalKMSixCompletedPairNative
import Mathlib.AlgebraicGeometry.Gluing

/-! The *actual* owned completed chart family, pair transitions and
native triple cocycle. These are shaped for the original six chart
Scheme.GlueData without assuming its existence. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedGlueTriple

open HROriginalKMSixArcPairPrincipal HROriginalKMSixCompletedPairPrincipal HROriginalKMSixCompletedPairSwap HROriginalKMSixCompletedPairNative
open HROriginalKMSixCompletedTripleMaps HROriginalKMSixCompletedTripleNativeTensor HROriginalKMSixOldTripleCocycle
open HROriginalKMPrincipalRingScheme HROriginalKMOriginalArcChartCompletedRings
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (t i : K) (hi : i ^ 2 = -1)

abbrev completedSixChart (a : Option (Fin 5)) : Scheme.{u} :=
  Spec (CommRingCat.of (secondCompletedArcTensor t (originalSixSurfaceWhole K a) i hi))

abbrev completedSixPair (a b : Option (Fin 5)) : Scheme.{u} :=
  Spec (CommRingCat.of (secondCompletedArcTensor t (originalSixSurfacePair K a b) i hi))

abbrev completedSixTriple (a b d : Option (Fin 5)) : Scheme.{u} :=
  Spec (CommRingCat.of (secondCompletedArcTensor t (originalSixTripleSurface K a b d) i hi))

def completedSixF (a b : Option (Fin 5)) : completedSixPair K t i hi a b ⟶ completedSixChart K t i hi a :=
  exactSpecMap (originalSixCompletedPairFstMap K t a b i hi)

theorem completedSixF_open (a b : Option (Fin 5)) : IsOpenImmersion (completedSixF K t i hi a b) :=
  originalSixCompletedPairFstOpen K t a b i hi

attribute [local instance] completedSixF_open

def completedSixT (a b : Option (Fin 5)) : completedSixPair K t i hi a b ⟶ completedSixPair K t i hi b a :=
  exactSpecMap (originalSixCompletedPairSwapMap K t a b i hi)

theorem completedSixTripleIsPullback (a b d : Option (Fin 5)) :
    IsPullback (exactSpecMap (originalSixCompletedTripleTensorLeft K a b d t i hi))
      (exactSpecMap (originalSixCompletedTripleTensorRight K a b d t i hi))
      (completedSixF K t i hi a b) (completedSixF K t i hi a d) :=
  originalSixCompletedTripleTensorPullback K a b d t i hi

def completedSixTripleIso (a b d : Option (Fin 5)) :
    completedSixTriple K t i hi a b d ≅ pullback (completedSixF K t i hi a b) (completedSixF K t i hi a d) :=
  (completedSixTripleIsPullback K t i hi a b d).isoPullback

theorem completedSixTripleIso_fst (a b d : Option (Fin 5)) :
    (completedSixTripleIso K t i hi a b d).hom ≫ pullback.fst (completedSixF K t i hi a b) (completedSixF K t i hi a d) =
      exactSpecMap (originalSixCompletedTripleTensorLeft K a b d t i hi) :=
  (completedSixTripleIsPullback K t i hi a b d).isoPullback_hom_fst

theorem completedSixTripleIso_snd (a b d : Option (Fin 5)) :
    (completedSixTripleIso K t i hi a b d).hom ≫ pullback.snd (completedSixF K t i hi a b) (completedSixF K t i hi a d) =
      exactSpecMap (originalSixCompletedTripleTensorRight K a b d t i hi) :=
  (completedSixTripleIsPullback K t i hi a b d).isoPullback_hom_snd

def completedSixRawRotate (a b d : Option (Fin 5)) : completedSixTriple K t i hi a b d ⟶ completedSixTriple K t i hi b d a :=
  exactSpecMap (originalSixCompletedTripleTensorRotate K a b d t i hi)

theorem completedSixRawRotate_fac (a b d : Option (Fin 5)) :
    completedSixRawRotate K t i hi a b d ≫ exactSpecMap (originalSixCompletedTripleTensorRight K b d a t i hi) =
      exactSpecMap (originalSixCompletedTripleTensorLeft K a b d t i hi) ≫ completedSixT K t i hi a b := by
  simp only [completedSixRawRotate, completedSixT, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    originalSixCompletedTripleTensorRotate_fac]

theorem completedSixRawRotate_cocycle (a b d : Option (Fin 5)) :
    completedSixRawRotate K t i hi a b d ≫ completedSixRawRotate K t i hi b d a ≫ completedSixRawRotate K t i hi d a b = 𝟙 _ := by
  simp only [completedSixRawRotate, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    originalSixCompletedTripleTensorRotate_cocycle, CommRingCat.ofHom_id, Spec.map_id]

def completedSixTripleTransition (a b d : Option (Fin 5)) :
    pullback (completedSixF K t i hi a b) (completedSixF K t i hi a d) ⟶ pullback (completedSixF K t i hi b d) (completedSixF K t i hi b a) :=
  (completedSixTripleIso K t i hi a b d).inv ≫ completedSixRawRotate K t i hi a b d ≫ (completedSixTripleIso K t i hi b d a).hom

theorem completedSixTripleTransition_fac (a b d : Option (Fin 5)) :
    completedSixTripleTransition K t i hi a b d ≫ pullback.snd (completedSixF K t i hi b d) (completedSixF K t i hi b a) =
      pullback.fst (completedSixF K t i hi a b) (completedSixF K t i hi a d) ≫ completedSixT K t i hi a b := by
  calc
    _ = (completedSixTripleIso K t i hi a b d).inv ≫ completedSixRawRotate K t i hi a b d ≫
          exactSpecMap (originalSixCompletedTripleTensorRight K b d a t i hi) := by
      simp only [completedSixTripleTransition, Category.assoc, completedSixTripleIso_snd]
    _ = (completedSixTripleIso K t i hi a b d).inv ≫ exactSpecMap (originalSixCompletedTripleTensorLeft K a b d t i hi) ≫ completedSixT K t i hi a b :=
      congrArg (fun v => (completedSixTripleIso K t i hi a b d).inv ≫ v) (completedSixRawRotate_fac K t i hi a b d)
    _ = _ := by
      rw [← completedSixTripleIso_fst K t i hi a b d]
      simp

theorem completedSixTripleTransition_cocycle (a b d : Option (Fin 5)) :
    completedSixTripleTransition K t i hi a b d ≫ completedSixTripleTransition K t i hi b d a ≫
      completedSixTripleTransition K t i hi d a b = 𝟙 _ := by
  calc
    _ = (completedSixTripleIso K t i hi a b d).inv ≫
          (completedSixRawRotate K t i hi a b d ≫ completedSixRawRotate K t i hi b d a ≫ completedSixRawRotate K t i hi d a b) ≫
          (completedSixTripleIso K t i hi a b d).hom := by
      simp only [completedSixTripleTransition, Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by rw [completedSixRawRotate_cocycle]; simp

#print axioms completedSixTripleIso_fst
#print axioms completedSixTripleIso_snd
#print axioms completedSixTripleTransition_fac
#print axioms completedSixTripleTransition_cocycle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedGlueTriple
