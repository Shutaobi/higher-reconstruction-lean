import HROriginalKMFirstUPuSpecOpen
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Original first u-graph is cartesian over the literal D(P_u)

Here the arbitrary ambient map is the original [A:B] wire coordinate map.
The only native existence used is pullback of the *actual principal open*
immersion. The comparison to that pullback is obtained from the exact open
range on the original wire chart and its two actual projection maps.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPuOpen

universe u

noncomputable section

variable (K : Type u) [Field K]

attribute [local instance] ambientPrincipalOpen_open graphPrincipalOpen_open

def principalPullbackIso :
    Spec (.of (OldUPrincipal K)) ≅
      pullback (toOriginalAmbient K) (ambientPrincipalOpen K) :=
  IsOpenImmersion.isoOfRangeEq (graphPrincipalOpen K)
    (pullback.fst (toOriginalAmbient K) (ambientPrincipalOpen K)) (by
      rw [IsOpenImmersion.range_pullback_fst_of_right]
      exact graphPrincipalOpen_is_ambient_preimage K)

theorem principalPullbackIso_fst :
    (principalPullbackIso K).hom ≫ pullback.fst (toOriginalAmbient K) (ambientPrincipalOpen K) =
      graphPrincipalOpen K :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem principalPullbackIso_snd :
    (principalPullbackIso K).hom ≫ pullback.snd (toOriginalAmbient K) (ambientPrincipalOpen K) =
      toOriginalPrincipalAmbient K := by
  rw [← cancel_mono (ambientPrincipalOpen K), Category.assoc, ← pullback.condition]
  rw [← Category.assoc, principalPullbackIso_fst]
  exact (principalSpec_square K).symm

theorem principalSpec_isPullback :
    IsPullback (graphPrincipalOpen K) (toOriginalPrincipalAmbient K)
      (toOriginalAmbient K) (ambientPrincipalOpen K) := by
  refine (IsPullback.of_hasPullback (toOriginalAmbient K) (ambientPrincipalOpen K)).of_iso
    (principalPullbackIso K).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [← principalPullbackIso_fst K, Category.assoc]
  · simp [← principalPullbackIso_snd K, Category.assoc]
  · simp
  · simp

def principalSpec_limit :
    IsLimit (PullbackCone.mk (graphPrincipalOpen K) (toOriginalPrincipalAmbient K)
      (principalSpec_square K).symm) :=
  (principalSpec_isPullback K).isLimit

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPuOpen

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPuOpen

#print axioms principalPullbackIso_fst
#print axioms principalPullbackIso_snd
#print axioms principalSpec_isPullback
#print axioms principalSpec_limit
