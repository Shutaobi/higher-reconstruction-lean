import HigherReconstruction.HRMarkedCFRealOriginalInsertionRows31

/-! The ordinary real-boundary row for every original graph edge,
not assuming Clean. Inner edges use the exact nonzero-scale
regularization; every other edge uses literal collapse at scale
and normal velocity zero. The marked outside point stays real. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)
set_option maxHeartbeats 1350000

def cfRealS2MarkTangentOnLine31 (Q : CFRealOuterVertex31 F → CFRealPointDirection31 K) : Prop :=
  (Q (cfRealOuterMark31 F L)).1.2 = 0 ∧ (Q (cfRealOuterMark31 F L)).2.2 = 0

theorem cfRealS2MarkTangentOnLine_eq31 (Q : CFRealOuterVertex31 F → CFRealPointDirection31 K)
    (hq : cfRealS2MarkTangentOnLine31 F L Q) :
    let q := Q (cfRealOuterMark31 F L)
    q = ((q.1.1,0),(q.2.1,0)) := by
  apply Prod.ext
  · exact Prod.ext rfl hq.1
  · exact Prod.ext rfl hq.2

def cfRealS2BoundaryEdge31 (P : CFRealInnerVertex31 F → CFRealPointDirection31 K)
    (Q : CFRealOuterVertex31 F → CFRealPointDirection31 K) (e : ↥G.arcs) : K :=
  if h : e.val ∈ F.inner then
    cfRealFactorSourceForm31 (cfDecodeInnerArc31 F L ⟨e.val,h⟩) P
  else
    let q := Q (cfRealOuterMark31 F L)
    cfRealInsertedParentForm31 F L q.1.1 0 q.2.1 0 P Q e.val

theorem cfRealS2BoundaryEdge_actualInner31 (P : CFRealInnerVertex31 F → CFRealPointDirection31 K)
    (Q : CFRealOuterVertex31 F → CFRealPointDirection31 K) (e : ↥G.arcs) (he : e.val ∈ F.inner)
    (s ds : K) (hs : s ≠ 0) :
    let q := Q (cfRealOuterMark31 F L)
    cfRealS2BoundaryEdge31 F L P Q e = cfRealInsertedParentForm31 F L q.1.1 s q.2.1 ds P Q e.val := by
  rw [cfRealS2BoundaryEdge31,dif_pos he]
  exact (cfRealInsertedInner31 F L _ s _ ds P Q ⟨e.val,he⟩ hs).symm

theorem cfRealS2BoundaryEdge_actualOuterPair31 (P : CFRealInnerVertex31 F → CFRealPointDirection31 K)
    (Q : CFRealOuterVertex31 F → CFRealPointDirection31 K) (e : ↥G.arcs) (he : e.val ∉ F.inner)
    (hq : cfRealS2MarkTangentOnLine31 F L Q) :
    let p := Q (cfDecodeOutsideTarget31 F L (.inl e.val.1))
    let r := Q (cfDecodeOutsideTarget31 F L e.val.2)
    cfRealS2BoundaryEdge31 F L P Q e = cfRealAmbientProp31 p.1 r.1 p.2 r.2 := by
  let q := Q (cfRealOuterMark31 F L)
  have hm : Q (cfRealOuterMark31 F L) = ((q.1.1,0),(q.2.1,0)) := cfRealS2MarkTangentOnLine_eq31 F L Q hq
  have h (v : Vertex b m) : cfRealInsertPair31 F L (Q (cfRealOuterMark31 F L)).1.1 0
      (Q (cfRealOuterMark31 F L)).2.1 0 P Q v = Q (cfDecodeOutsideTarget31 F L v) :=
    cfRealInsertPair_face31 F L q.1.1 q.2.1 P Q v hm
  simp only [cfRealS2BoundaryEdge31,dif_neg he,cfRealInsertedParentForm31,cfRealFactorSourceForm31]
  rw [h (.inl e.val.1),h e.val.2]

#print axioms cfRealS2MarkTangentOnLine_eq31
#print axioms cfRealS2BoundaryEdge_actualInner31
#print axioms cfRealS2BoundaryEdge_actualOuterPair31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
