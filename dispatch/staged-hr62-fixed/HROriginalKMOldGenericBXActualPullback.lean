import HROriginalKMOldGenericBXRead
import HROriginalKMIndependentOldRawIsoOverWire

/-! Over the same old D(B), X′-principal window, the exact full
independent old contraction is its own base open. Both stages use
the native principal identity pullback, and the final comparison
is the existing isomorphism over the literal Wire projection. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB

open HROriginalFirstWire HROriginalWireBase HROriginalFirstVWireSide HROriginalFirstWireOffVGlobal
open HROriginalSecondSixthGlue HROriginalSecondOffEight HROriginalKMIndependentOldRawAtlas
open HROriginalKMNamedSixFaithfulTarget
open HROriginalKMPrincipalRingScheme HROriginalKMOffOpenIdentityGlue HROriginalKMOffIdentityPasting
universe u
variable (K : Type u) [Field K]

def originalOldWireBXOpen :
    Spec (CommRingCat.of (OriginalOldWireBX K)) ⟶ Spec (CommRingCat.of (HROriginalWireBase.Surface K)) :=
  exactPrincipalSpec (originalOldWireBXDen K) ≫ exactPrincipalSpec (originalVWireSide K).b

theorem originalOldWireBXOpen_isOpen : IsOpenImmersion (originalOldWireBXOpen K) := by
  letI := exactPrincipalSpec_open (originalOldWireBXDen K)
  letI := exactPrincipalSpec_open (originalVWireSide K).b
  unfold originalOldWireBXOpen
  infer_instance

variable [CharZero K]

def originalOldWireBXLiftSix : Spec (CommRingCat.of (OriginalOldWireBX K)) ⟶ literalSixChartScheme K :=
  originalOldWireBXToOffX K ≫ originalSecondOffLift K originalOldWireBXLabel

theorem originalOldWireBX_six_isPullback :
    IsPullback (originalOldWireBXLiftSix K) (𝟙 _) (originalSixWireProjection K) (originalOldWireBXOpen K) := by
  have f := identityPullback_precomp (originalFirstWire_over_B_isPullback K)
    (exactPrincipalSpec (originalOldWireBXDen K))
  have g := identityPullback_precomp (originalSecondOffPiece_isPullback K originalOldWireBXLabel)
    (originalOldWireBXToOffX K)
  rw [← originalOldWireBX_same_first K] at g
  exact identityPullback_paste_vert f g

def originalOldWireBXLiftIndependent :
    Spec (CommRingCat.of (OriginalOldWireBX K)) ⟶ independentOldRawScheme K :=
  originalOldWireBXLiftSix K ≫ (nativeToIndependentOldRawIso K).hom

theorem originalOldWireBX_independent_isPullback :
    IsPullback (originalOldWireBXLiftIndependent K) (𝟙 _)
      (independentOldRawWireProjection K) (originalOldWireBXOpen K) := by
  refine (originalOldWireBX_six_isPullback K).of_iso (Iso.refl _) (nativeToIndependentOldRawIso K)
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp, originalOldWireBXLiftIndependent]
  · simp
  · simpa only [Iso.refl_hom, Category.comp_id] using (nativeToIndependentOldRawIso_over_wire K).symm
  · simp

#print axioms originalOldWireBXOpen_isOpen
#print axioms originalOldWireBX_six_isPullback
#print axioms originalOldWireBX_independent_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
end
