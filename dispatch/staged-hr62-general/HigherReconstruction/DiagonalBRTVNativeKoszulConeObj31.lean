import HigherReconstruction.DiagonalBRTVNativeKoszulConeBack31
import HigherReconstruction.DiagonalBRTVNativeKoszulIndexedAction31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldOddPrimitive31

/-! The actual native strict K-cone, with the original native base, is
folded into a contractible curved object when its original arrow is a
quasi-isomorphism between termwise-projective bounded carriers. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F}
variable (f : A ⟶ B)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def koszulNativeConeAction31 : Fibre.KoszulGradedAction31 (koszulNativeConeBase31 f) F :=
  koszulAction_of_indexed31 (koszulNativeConeBase31 f)
    ⟨koszulNativeConeBack31 f,koszulNativeConeBack_square31 f,koszulNativeConeBack_d31 f⟩

def koszulNativeConeObj31 : KoszulBounded31 F :=
  ⟨koszulNativeConeBase31 f,koszulNativeConeAction31 f⟩

theorem koszulNativeCone_term_projective31
    (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
    (hB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i)) (i : ℤ) :
    Module.Projective (P k I) ((koszulNativeConeObj31 f).base.cochain.X i) := by
  letI := hA (i+1)
  letI := hB i
  change Module.Projective (P k I) (B.base.cochain.X i × A.base.cochain.X (i+1))
  infer_instance

theorem koszulNativeConeFold_primitive31 (hf : quasi31 F f)
    (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
    (hB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i)) :
    ∃ u : Module.End (P k I) (foldTotalCarrier31 (koszulNativeConeObj31 f)),
      foldTotalCurved31 (koszulNativeConeObj31 f) * u + u * foldTotalCurved31 (koszulNativeConeObj31 f) = 1 ∧
      ∀ p q : ℤ, q%2=(p+1)%2 →
        (foldParityProject31 (koszulNativeConeObj31 f) q).comp u =
          u.comp (foldParityProject31 (koszulNativeConeObj31 f) p) :=
  foldAcyclicPrimitive31 (koszulNativeConeObj31 f) (koszulNativeConeBase_acyclic31 f hf)
    (koszulNativeCone_term_projective31 f hA hB)

#print axioms koszulNativeConeAction31
#print axioms koszulNativeCone_term_projective31
#print axioms koszulNativeConeFold_primitive31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
