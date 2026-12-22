import HROriginalKMOldGenericBXActualPullback
import HROriginalKMOldGenericBXToFaithfulField

/-! The entire independent old resolution over the exact faithful
field read is Spec of that field, by base change of the checked
original double principal window. Its lower map is the supplied
Wire ring map, not a newly chosen point of a convenient chart. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
open HROriginalFirstVWireSide HROriginalKMIndependentOldRawAtlas
open HROriginalKMPrincipalRingScheme HROriginalKMOffOpenIdentityGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {F : Type u} [Field F] (f : HROriginalWireBase.Surface K →+* F) (hf : Function.Injective f)

theorem originalOldWireFaithfulField_window :
    exactSpecMap (originalOldWireBXToFaithfulField K f hf) ≫ originalOldWireBXOpen K = exactSpecMap f := by
  have h : exactSpecMap (originalOldWireBXToFaithfulField K f hf) ≫ originalOldWireBXOpen K =
      exactSpecMap (((originalOldWireBXToFaithfulField K f hf).comp
        (algebraMap (OriginalOldWireB K) (OriginalOldWireBX K))).comp
        (algebraMap (HROriginalWireBase.Surface K) (OriginalOldWireB K))) := by
    simp only [originalOldWireBXOpen, exactPrincipalSpec, exactSpecMap, ← Category.assoc,
      ← Spec.map_comp, CommRingCat.ofHom_comp]
  rw [h, originalOldWireBXToFaithfulField_wire]

def originalOldWireFaithfulFieldLift : Spec (CommRingCat.of F) ⟶ independentOldRawScheme K :=
  exactSpecMap (originalOldWireBXToFaithfulField K f hf) ≫ originalOldWireBXLiftIndependent K

theorem originalOldWireFaithfulField_isPullback :
    IsPullback (originalOldWireFaithfulFieldLift K f hf) (𝟙 _)
      (independentOldRawWireProjection K) (exactSpecMap f) := by
  have h := identityPullback_precomp (originalOldWireBX_independent_isPullback K)
    (exactSpecMap (originalOldWireBXToFaithfulField K f hf))
  rw [originalOldWireFaithfulField_window K f hf] at h
  exact h

#print axioms originalOldWireFaithfulField_window
#print axioms originalOldWireFaithfulField_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
end
