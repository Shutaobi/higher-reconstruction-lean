import HROriginalKMOldGenericFaithfulFieldPullback
import HROriginalKMPublishedIndependentArcOverCartan

/-! The true double-principal old BX lift and the exact faithful
field lift have the original Cartan read through Wire. This is
before any arc or completion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HROriginalKMOriginalCartanBase HROriginalPublishedIndependentCartan
open HROriginalKMIndependentOldRawAtlas HROriginalKMPrincipalRingScheme HROriginalFirstVWireSide
universe u
variable (K : Type u) [Field K]

def originalOldWireBXBaseRead : HROriginalWireBase.Surface K →+* OriginalOldWireBX K :=
  (algebraMap (OriginalOldWireB K) (OriginalOldWireBX K)).comp
    (algebraMap (HROriginalWireBase.Surface K) (OriginalOldWireB K))

def originalOldWireBXCartanRead : OriginalParameters K →+* OriginalOldWireBX K :=
  (originalOldWireBXBaseRead K).comp (originalBToSurface K)

variable [CharZero K]

theorem originalOldWireBXLiftIndependent_reads_wire :
    originalOldWireBXLiftIndependent K ≫ independentOldRawWireProjection K =
      originalOldWireBXOpen K :=
  (originalOldWireBX_independent_isPullback K).w.trans (Category.id_comp _)

theorem originalOldWireBXLiftIndependent_reads_Cartan :
    originalOldWireBXLiftIndependent K ≫ independentOldRawToCartan K =
      exactSpecMap (originalOldWireBXCartanRead K) := by
  change originalOldWireBXLiftIndependent K ≫
    independentOldRawWireProjection K ≫ exactSpecMap (originalBToSurface K) = _
  rw [← Category.assoc, originalOldWireBXLiftIndependent_reads_wire]
  simp only [originalOldWireBXOpen, exactPrincipalSpec, exactSpecMap, originalOldWireBXCartanRead,
    originalOldWireBXBaseRead, ← Category.assoc, ← Spec.map_comp, CommRingCat.ofHom_comp]

variable {F : Type u} [Field F] (f : HROriginalWireBase.Surface K →+* F) (hf : Function.Injective f)

theorem originalOldWireBXToFaithfulField_reads_Cartan :
    (originalOldWireBXToFaithfulField K f hf).comp (originalOldWireBXCartanRead K) =
      f.comp (originalBToSurface K) := by
  apply RingHom.ext
  intro b
  exact DFunLike.congr_fun (originalOldWireBXToFaithfulField_wire K f hf) (originalBToSurface K b)

theorem originalOldWireFaithfulFieldLift_reads_Cartan :
    originalOldWireFaithfulFieldLift K f hf ≫ independentOldRawToCartan K =
      exactSpecMap (f.comp (originalBToSurface K)) := by
  rw [originalOldWireFaithfulFieldLift, Category.assoc, originalOldWireBXLiftIndependent_reads_Cartan]
  have h : exactSpecMap (originalOldWireBXToFaithfulField K f hf) ≫
      exactSpecMap (originalOldWireBXCartanRead K) =
        exactSpecMap ((originalOldWireBXToFaithfulField K f hf).comp (originalOldWireBXCartanRead K)) := by
    simp only [exactSpecMap, ← Spec.map_comp, CommRingCat.ofHom_comp]
  exact h.trans (congrArg (fun q : OriginalParameters K →+* F => exactSpecMap q)
    (originalOldWireBXToFaithfulField_reads_Cartan K f hf))

#print axioms originalOldWireBXLiftIndependent_reads_Cartan
#print axioms originalOldWireBXToFaithfulField_reads_Cartan
#print axioms originalOldWireFaithfulFieldLift_reads_Cartan
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
end
