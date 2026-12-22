import HigherReconstruction.DiagonalBRTVNativeKoszulBackAction31
import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31

/-! The genuine native cone with the required (-h_A) on the shifted
source. Its mixed terms cancel by the given strict K-naturality. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F}
variable (f : A ⟶ B)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev koszulNativeConeBase31 : BoundedCoh (P k I) :=
  chainCone31 (show A.base ⟶ B.base from f.val)

def koszulNativeConeBack31 (i : ℤ) :
    (koszulNativeConeBase31 f).cochain.X (i+1) →ₗ[P k I] (koszulNativeConeBase31 f).cochain.X i :=
  ((koszulBack31 B i).comp (LinearMap.fst _ _ _)).prod
    ((-(koszulBack31 A (i+1))).comp (LinearMap.snd _ _ _))

theorem koszulNativeConeBack_square31 (i : ℤ) (z : (koszulNativeConeBase31 f).cochain.X (i+1+1)) :
    koszulNativeConeBack31 f i (koszulNativeConeBack31 f (i+1) z) = 0 := by
  apply Prod.ext
  · exact koszulBack_square31 B i z.1
  · change -(koszulBack31 A (i+1) (-(koszulBack31 A (i+1+1) z.2))) = 0
    rw [map_neg,neg_neg,koszulBack_square31]

theorem koszulNativeConeBack_d31 (i : ℤ) (z : (koszulNativeConeBase31 f).cochain.X (i+1)) :
    (koszulNativeConeBase31 f).cochain.d i (koszulNativeConeBack31 f i z) +
      koszulNativeConeBack31 f (i+1) ((koszulNativeConeBase31 f).cochain.d (i+1) z) = F • z := by
  apply Prod.ext
  · change (B.base.cochain.d i (koszulBack31 B i z.1) + f.val.app (i+1) (-(koszulBack31 A (i+1) z.2))) +
        koszulBack31 B (i+1) (B.base.cochain.d (i+1) z.1 + f.val.app (i+1+1) z.2) = F • z.1
    rw [map_neg,map_add,← koszulBack_map31 f (i+1) z.2]
    calc
      _ = B.base.cochain.d i (koszulBack31 B i z.1) +
          koszulBack31 B (i+1) (B.base.cochain.d (i+1) z.1) := by abel
      _ = _ := koszulBack_d31 B i z.1
  · change -(A.base.cochain.d (i+1) (-(koszulBack31 A (i+1) z.2))) +
        -(koszulBack31 A (i+1+1) (-(A.base.cochain.d (i+1+1) z.2))) = F • z.2
    rw [map_neg,neg_neg,map_neg,neg_neg]
    exact koszulBack_d31 A (i+1) z.2

theorem koszulNativeConeBase_acyclic31 (hf : quasi31 F f) :
    DiagonalEnriched.Acyclic (koszulNativeConeBase31 f).cochain :=
  (chainCone31_acyclic_iff (show A.base ⟶ B.base from f.val)).2 hf

#print axioms koszulNativeConeBack_square31
#print axioms koszulNativeConeBack_d31
#print axioms koszulNativeConeBase_acyclic31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
