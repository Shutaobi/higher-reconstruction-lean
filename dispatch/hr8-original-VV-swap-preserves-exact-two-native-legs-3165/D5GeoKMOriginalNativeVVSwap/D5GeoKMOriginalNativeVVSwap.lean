import D5GeoKMOriginalNativeVVOverWire
import HROriginalKMSixPairSwapRing

/-! Actual native completed reversal of a residual overlap.  Its map
is defined by the old named reversal and the fixed completed base,
not by transporting the completed pair tensor's reversal. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixPairSwapRing HROriginalKMSixArcPairPrincipal
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r s : Fin 5)

private theorem originalNativeVVSwap_square :
    CommRingCat.ofHom (originalSixSurfacePair K (some s) (some r)) ≫
        (originalSixPairSwapRing K (some r) (some s) ≫ CommRingCat.ofHom (originalNativeVVOld c i r s)) =
      CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2) ≫
        CommRingCat.ofHom (originalNativeVVBase c i r s) := by
  rw [← Category.assoc]
  calc
    _ = CommRingCat.ofHom (originalSixSurfacePair K (some r) (some s)) ≫
          CommRingCat.ofHom (originalNativeVVOld c i r s) :=
      congrArg (fun q => q ≫ CommRingCat.ofHom (originalNativeVVOld c i r s))
        (originalSixPairSwapRing_over_surface K (some r) (some s))
    _ = _ := (originalNativeVV_isPushout c i r s).w

def originalNativeVVSwap :
    CommRingCat.of (OriginalNativeVV c i s r) ⟶ CommRingCat.of (OriginalNativeVV c i r s) :=
  (originalNativeVV_isPushout c i s r).desc
    (originalSixPairSwapRing K (some r) (some s) ≫ CommRingCat.ofHom (originalNativeVVOld c i r s))
    (CommRingCat.ofHom (originalNativeVVBase c i r s)) (originalNativeVVSwap_square c i r s)

theorem originalNativeVVSwap_old :
    CommRingCat.ofHom (originalNativeVVOld c i s r) ≫ originalNativeVVSwap c i r s =
      originalSixPairSwapRing K (some r) (some s) ≫ CommRingCat.ofHom (originalNativeVVOld c i r s) :=
  (originalNativeVV_isPushout c i s r).inl_desc _ _ (originalNativeVVSwap_square c i r s)

theorem originalNativeVVSwap_completed :
    CommRingCat.ofHom (originalNativeVVBase c i s r) ≫ originalNativeVVSwap c i r s =
      CommRingCat.ofHom (originalNativeVVBase c i r s) :=
  (originalNativeVV_isPushout c i s r).inr_desc _ _ (originalNativeVVSwap_square c i r s)

theorem originalNativeVVSwap_involution :
    originalNativeVVSwap c i r s ≫ originalNativeVVSwap c i s r = 𝟙 _ := by
  apply (originalNativeVV_isPushout c i s r).hom_ext
  · rw [← Category.assoc, originalNativeVVSwap_old, Category.assoc,
      originalNativeVVSwap_old, ← Category.assoc, originalSixPairSwapRing_involution,
      Category.id_comp, Category.comp_id]
  · rw [← Category.assoc, originalNativeVVSwap_completed, originalNativeVVSwap_completed, Category.comp_id]

def originalNativeVVSwapIso :
    CommRingCat.of (OriginalNativeVV c i s r) ≅ CommRingCat.of (OriginalNativeVV c i r s) where
  hom := originalNativeVVSwap c i r s
  inv := originalNativeVVSwap c i s r
  hom_inv_id := originalNativeVVSwap_involution c i r s
  inv_hom_id := originalNativeVVSwap_involution c i s r

#print axioms originalNativeVVSwap_old
#print axioms originalNativeVVSwap_completed
#print axioms originalNativeVVSwap_involution
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
