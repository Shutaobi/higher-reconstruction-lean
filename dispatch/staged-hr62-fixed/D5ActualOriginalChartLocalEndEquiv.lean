import D5ActualAtlasChartPrincipalEndGlueNatural
import D5ActualAtlasChartOverlapTopRead

/-! On the actual affine chart the ordinary End of its sections is
equivalent to endomorphism actions on the same restricted sheaf,
with original evaluation as the forward map. This does not read a
global End from one chart. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}} {T : X.Modules}

theorem nativeActualAtlasLocalEnd_ext {U : X.Opens} (P Q : AtlasLocalEnd T U)
    (h : ∀ W (hW : W ≤ U), P.on W hW = Q.on W hW) : P = Q := by
  have eqOn : P.on = Q.on := funext fun W => funext fun hW => h W hW
  cases P
  cases Q
  cases eqOn
  rfl

def nativeActualOriginalChartLocalEndEquiv
    (j : Spec A ⟶ X) [IsOpenImmersion j] (L : NativeOriginalChartSectionLocalizations j T) :
    AtlasLocalEnd T j.opensRange ≃ Module.End (chartRing j.opensRange) (chartSections j.opensRange T) where
  toFun f := f.on j.opensRange le_rfl
  invFun g := (L.basicEndFamily g).asAtlasLocalEnd
  left_inv f := by
    apply nativeActualAtlasLocalEnd_ext
    intro W hW
    exact nativeActualAtlasLocalEnd_eq_of_chartTopRead j T
      (L.basicEndFamily (f.on j.opensRange le_rfl)).asAtlasLocalEnd f
      L.S L.ringLoc L.modLoc (L.asAtlasLocalEnd_reads_actualTop (f.on j.opensRange le_rfl)) W hW
  right_inv f := L.asAtlasLocalEnd_reads_actualTop f

theorem nativeActualOriginalChartLocalEndEquiv_reads_top
    (j : Spec A ⟶ X) [IsOpenImmersion j] (L : NativeOriginalChartSectionLocalizations j T)
    (f : AtlasLocalEnd T j.opensRange) :
    nativeActualOriginalChartLocalEndEquiv j L f = f.on j.opensRange le_rfl := rfl

#print axioms nativeActualAtlasLocalEnd_ext
#print axioms nativeActualOriginalChartLocalEndEquiv
#print axioms nativeActualOriginalChartLocalEndEquiv_reads_top
end HigherReconstruction.D5ActualAffine
end
