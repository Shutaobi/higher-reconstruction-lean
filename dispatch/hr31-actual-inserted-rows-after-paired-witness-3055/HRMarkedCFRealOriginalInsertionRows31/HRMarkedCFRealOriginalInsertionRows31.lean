import HigherReconstruction.HRMarkedCFRealOriginalInsertionPairs31

/-! Literal original parent edges restrict to the original factors.
Only the actual inside arcs permit the nonzero affine rescaling. Every
actual exterior arc has the contracted factor value at zero normal
coordinate and with zero normal velocity. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 145000

def cfRealFactorSourceForm31 {a m : ℕ} (e : Fin a × (Fin a ⊕ Fin m))
    (P : Fin a ⊕ Fin m → CFRealPointDirection31 K) : K :=
  let p := P (.inl e.1)
  let q := P e.2
  cfRealAmbientProp31 p.1 q.1 p.2 q.2

def cfRealInsertedParentForm31 (a s da ds : K) (P : CFRealInnerVertex31 F → CFRealPointDirection31 K)
    (Q : CFRealOuterVertex31 F → CFRealPointDirection31 K) (e : Arc b m) : K :=
  cfRealFactorSourceForm31 e (cfRealInsertPair31 F L a s da ds P Q)

theorem cfRealInsertedInner31 (a s da ds : K) (P : CFRealInnerVertex31 F → CFRealPointDirection31 K)
    (Q : CFRealOuterVertex31 F → CFRealPointDirection31 K) (e : ↥F.inner) (hs : s ≠ 0) :
    cfRealInsertedParentForm31 F L a s da ds P Q e.val =
      cfRealFactorSourceForm31 (cfDecodeInnerArc31 F L e) P := by
  simp only [cfRealInsertedParentForm31,cfRealFactorSourceForm31,cfRealInsertPair31,
    cfRealInsertionTag_innerSource31 F L e,cfRealInsertionTag_innerTarget31 F L e,
    Sum.elim_inl,cfRealApplyAffinePair31,cfRealAmbientProp31]
  exact cfAffinePropagator31 a s da ds hs _ _ _ _

theorem cfRealInsertedOuter31 (a da : K) (P : CFRealInnerVertex31 F → CFRealPointDirection31 K)
    (Q : CFRealOuterVertex31 F → CFRealPointDirection31 K) (e : ↥(cfRealFaceOuterArcset31 F))
    (hm : Q (cfRealOuterMark31 F L) = ((a,0),(da,0))) :
    cfRealInsertedParentForm31 F L a 0 da 0 P Q e.val =
      cfRealFactorSourceForm31 (cfDecodeOutsideArc31 F L e) Q := by
  simp only [cfRealInsertedParentForm31,cfRealFactorSourceForm31,
    cfRealInsertPair_face31 F L a da P Q _ hm,cfRealOuterTagSource31 F L e,cfDecodeOutsideArc31]

#print axioms cfRealInsertedInner31
#print axioms cfRealInsertedOuter31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
