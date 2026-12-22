import D5ActualOriginalOldBXCartanRead
import D5ActualOriginalOldBXLiftOpen
import D5ActualChartRingIsoSameScalar
import D5ActualContractionGammaHomCompSpecMap

/-! The field scalars on sections of the actual old BX open are
the literal faithful Wire-to-field read composed with the actual
original Cartan. No unrelated affine ring or local action is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalOldGenericB HROriginalKMOriginalCartanBase HROriginalPublishedIndependentCartan
open HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev nativeD5OriginalOldBXWindow : (independentOldRawScheme K).Opens := by
  letI : IsOpenImmersion (originalOldWireBXLiftIndependent K) :=
    originalOldWireBXLiftIndependent_isOpen K
  exact (originalOldWireBXLiftIndependent K).opensRange

def nativeD5OriginalOldBXChartRingIso :
    (independentOldRawScheme K).presheaf.obj (op (nativeD5OriginalOldBXWindow K)) ≅
      CommRingCat.of (OriginalOldWireBX K) := by
  letI : IsOpenImmersion (originalOldWireBXLiftIndependent K) :=
    originalOldWireBXLiftIndependent_isOpen K
  exact nativeActualChartRingIso (originalOldWireBXLiftIndependent K)

abbrev nativeD5OriginalOldBXGlobalCartan :
    OriginalParameters K →+*
      (independentOldRawScheme K).presheaf.obj (op (⊤ : (independentOldRawScheme K).Opens)) :=
  (nativeActualContractionGammaHom (independentOldRawWireProjection K)).comp (originalBToSurface K)

def nativeD5OriginalOldBXLocalCartan :
    OriginalParameters K →+*
      (independentOldRawScheme K).presheaf.obj (op (nativeD5OriginalOldBXWindow K)) :=
  nativeActualOpenBaseScalar (nativeD5OriginalOldBXGlobalCartan K) (nativeD5OriginalOldBXWindow K)

theorem nativeD5OriginalOldBXChartRingIso_reads_Cartan (b : OriginalParameters K) :
    (nativeD5OriginalOldBXChartRingIso K).hom (nativeD5OriginalOldBXLocalCartan K b) =
      originalOldWireBXCartanRead K b := by
  let j := originalOldWireBXLiftIndependent K
  letI : IsOpenImmersion j := originalOldWireBXLiftIndependent_isOpen K
  have hΓ : nativeActualContractionGammaHom (independentOldRawToCartan K) =
      nativeD5OriginalOldBXGlobalCartan K :=
    nativeActualContractionGammaHom_compSpecMap (independentOldRawWireProjection K)
      (CommRingCat.ofHom (originalBToSurface K))
  change (nativeActualChartRingIso j).hom
    (nativeActualOpenBaseScalar (nativeD5OriginalOldBXGlobalCartan K) j.opensRange b) = _
  rw [nativeActualChartRingIso_sameSpecHom j, ← hΓ]
  exact nativeActualOpenSpecSectionIso_reads_scalar j (independentOldRawToCartan K)
    (CommRingCat.ofHom (originalOldWireBXCartanRead K)) (originalOldWireBXLiftIndependent_reads_Cartan K) b

variable {F : Type u} [Field F] (f : HROriginalWireBase.Surface K →+* F) (hf : Function.Injective f)

def nativeD5OriginalOldBXFieldRead :
    (independentOldRawScheme K).presheaf.obj (op (nativeD5OriginalOldBXWindow K)) →+* F :=
  (originalOldWireBXToFaithfulField K f hf).comp (nativeD5OriginalOldBXChartRingIso K).hom.hom

theorem nativeD5OriginalOldBXFieldRead_Cartan :
    (nativeD5OriginalOldBXFieldRead K f hf).comp (nativeD5OriginalOldBXLocalCartan K) =
      f.comp (originalBToSurface K) := by
  apply RingHom.ext
  intro b
  change originalOldWireBXToFaithfulField K f hf
    ((nativeD5OriginalOldBXChartRingIso K).hom (nativeD5OriginalOldBXLocalCartan K b)) = _
  rw [nativeD5OriginalOldBXChartRingIso_reads_Cartan]
  exact DFunLike.congr_fun (originalOldWireBXToFaithfulField_reads_Cartan K f hf) b

#print axioms nativeD5OriginalOldBXChartRingIso_reads_Cartan
#print axioms nativeD5OriginalOldBXFieldRead_Cartan
end HigherReconstruction.D5ActualAffine
end
