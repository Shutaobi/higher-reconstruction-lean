import HigherReconstruction.HRMarkedCFOriginalCompactBoundaryLabels31
import HigherReconstruction.HRMarkedCFRealS2OriginalLocal31

/-! The actual all-S2 branch of compact Stokes, with the original
edge restrictions built in. The sum over the complete ordered labels
can discard dirty faces by the actual original determinant theorem,
without a Clean assumption on the geometric input. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open FaceCensus Motion.Stokes.Configuration RealFace
open scoped Classical BigOperators
universe z
variable {K : Type z} [Field K] {b m : ℕ} {G : Codim b m}
set_option maxHeartbeats 1540000

structure CFOriginalS2FaceInputs31 (K : Type z) [Field K] (F : RealFace G) where
  labels : F.Labels
  X : Type z
  axes : ↥G.arcs ≃ CFRealS2TangentAxes31 F
  P : X → CFRealInnerVertex31 F → K × K
  Q : X → CFRealOuterVertex31 F → K × K
  dP : X → Fin F.innerdim → CFRealInnerVertex31 F → K × K
  dQ : X → Fin F.outerdim → CFRealOuterVertex31 F → K × K
  mark : ∀ x, (Q x (cfRealOuterMark31 F labels)).2 = 0
  tangentMark : ∀ x j, (dQ x j (cfRealOuterMark31 F labels)).2 = 0
  integral : (X → K) → K
  zero_integral : integral 0 = 0

namespace CFOriginalS2FaceInputs31
variable {F : RealFace G} (D : CFOriginalS2FaceInputs31 K F)
variable [LinearOrder K] {k : Type} [Field k]

def originalValue (A : Analytic K k) : k :=
  (cfRealS2OriginalLocal31 F D.labels D.X D.axes D.P D.Q D.dP D.dQ
    D.mark D.tangentMark D.integral D.zero_integral).value A

theorem originalValue_dirty31 (A : Analytic K k) (bad : ¬ F.Clean) : D.originalValue A = 0 :=
  cfRealS2OriginalLocal_discard31 F D.labels D.X D.axes D.P D.Q D.dP D.dQ
    D.mark D.tangentMark D.integral D.zero_integral A bad

end CFOriginalS2FaceInputs31
variable [LinearOrder K] {k : Type} [Field k]

theorem cfOriginalS2Sum_onlyClean31 (A : Analytic K k)
    (D : ∀ p : CFKontsevichOrderedS2Label31 b m, CFOriginalS2FaceInputs31 K (cfKontsevichOrderedS2ToRealFace31 G p)) :
    letI := cfOriginalOrderedS2Fintype31 b m
    (∑ p : CFKontsevichOrderedS2Label31 b m, (D p).originalValue A) =
      ∑ p ∈ (Finset.univ.filter fun p => (cfKontsevichOrderedS2ToRealFace31 G p).Clean),
        (D p).originalValue A := by
  letI := cfOriginalOrderedS2Fintype31 b m
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hn
  exact (D i).originalValue_dirty31 A (fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩))

#print axioms CFOriginalS2FaceInputs31.originalValue_dirty31
#print axioms cfOriginalS2Sum_onlyClean31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
