import HigherReconstruction.HRMarkedCFRealS2UnfilteredBoundaryEdge31

/-! Original Type-(a) escape and parallel terms on every actual
face, without constructing a Clean factor or assuming its row
conditions. These are the actual reasons those terms do not
contribute to the Stokes boundary integral. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)
set_option maxHeartbeats 1550000

theorem cfRealS2BoundaryEdge_escapeZero31 (P : CFRealInnerVertex31 F → CFRealPointDirection31 K)
    (Q : CFRealOuterVertex31 F → CFRealPointDirection31 K) (hq : cfRealS2MarkTangentOnLine31 F L Q)
    (e : ↥G.arcs) (he : F.escapes e) : cfRealS2BoundaryEdge31 F L P Q e = 0 := by
  have hi : e.val ∉ F.inner := fun hi => he.2 (Finset.mem_filter.mp hi).2.2
  have hm : cfDecodeOutsideTarget31 F L (.inl e.val.1) = cfRealOuterMark31 F L := by
    simp [cfDecodeOutsideTarget31,cfRealOuterMark31,inside,he.1]
  rw [cfRealS2BoundaryEdge_actualOuterPair31 F L P Q e hi hq,hm,cfRealS2MarkTangentOnLine_eq31 F L Q hq]
  simp [cfRealAmbientProp31,bar]

theorem cfRealS2ContractedTargets_same31 (e f : ↥G.arcs) (h : F.contracted e = F.contracted f) :
    cfDecodeOutsideTarget31 F L e.val.2 = cfDecodeOutsideTarget31 F L f.val.2 := by
  have ht := congrArg Prod.snd h
  change (if inside F.aerials F.grounds e.val.2 then (none : Option (Vertex b m)) else some e.val.2) =
    (if inside F.aerials F.grounds f.val.2 then none else some f.val.2) at ht
  by_cases he : inside F.aerials F.grounds e.val.2 <;> by_cases hf : inside F.aerials F.grounds f.val.2
  · rw [cfDecodeOutsideTarget31,cfDecodeOutsideTarget31,dif_pos he,dif_pos hf]
  · simp only [if_pos he,if_neg hf] at ht
    cases ht
  · simp only [if_neg he,if_pos hf] at ht
    cases ht
  · have e' : e.val.2 = f.val.2 := Option.some.inj (by simpa only [if_neg he,if_neg hf] using ht)
    rw [e']

theorem cfRealS2BoundaryEdge_parallelSame31 (P : CFRealInnerVertex31 F → CFRealPointDirection31 K)
    (Q : CFRealOuterVertex31 F → CFRealPointDirection31 K) (hq : cfRealS2MarkTangentOnLine31 F L Q)
    (e f : ↥G.arcs) (h : F.parallel e f) :
    cfRealS2BoundaryEdge31 F L P Q e = cfRealS2BoundaryEdge31 F L P Q f := by
  have he : e.val ∉ F.inner := fun hi => h.1 (Finset.mem_filter.mp hi).2.1
  have hf : f.val ∉ F.inner := fun hi => h.2.1 (Finset.mem_filter.mp hi).2.1
  have hs : e.val.1 = f.val.1 :=
    congrArg (fun x : Fin (b+1) × Option (Vertex b m) => x.1) h.2.2
  have ht := cfRealS2ContractedTargets_same31 F L e f h.2.2
  rw [cfRealS2BoundaryEdge_actualOuterPair31 F L P Q e he hq,
    cfRealS2BoundaryEdge_actualOuterPair31 F L P Q f hf hq,hs,ht]

#print axioms cfRealS2BoundaryEdge_escapeZero31
#print axioms cfRealS2ContractedTargets_same31
#print axioms cfRealS2BoundaryEdge_parallelSame31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
