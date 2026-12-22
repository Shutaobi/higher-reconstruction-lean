import HigherReconstruction.HRMarkedCFRealS2UnfilteredBoundaryEdge31

/-! Exact original real-face product chart tangent separation,
independent of the no-escape/no-parallel and edge-count hypotheses.
Columns can be indexed by the caller's actual ordered axes. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)
set_option maxHeartbeats 1580000

abbrev CFRealS2TangentAxes31 := Fin F.innerdim ⊕ Fin F.outerdim

def cfRealS2TangentInside31 (c : CFRealS2TangentAxes31 F) : Bool :=
  Sum.elim (fun _ => true) (fun _ => false) c

def cfRealS2AlongInner31 (P : CFRealInnerVertex31 F → K × K)
    (dP : Fin F.innerdim → CFRealInnerVertex31 F → K × K) (c : CFRealS2TangentAxes31 F)
    (v : CFRealInnerVertex31 F) : CFRealPointDirection31 K :=
  (P v,Sum.elim (fun i => dP i v) (fun _ => 0) c)

def cfRealS2AlongOuter31 (Q : CFRealOuterVertex31 F → K × K)
    (dQ : Fin F.outerdim → CFRealOuterVertex31 F → K × K) (c : CFRealS2TangentAxes31 F)
    (v : CFRealOuterVertex31 F) : CFRealPointDirection31 K :=
  (Q v,Sum.elim (fun _ => 0) (fun i => dQ i v) c)

theorem cfRealS2AlongOuter_mark31 (Q : CFRealOuterVertex31 F → K × K)
    (dQ : Fin F.outerdim → CFRealOuterVertex31 F → K × K)
    (hQ : (Q (cfRealOuterMark31 F L)).2 = 0)
    (hdQ : ∀ i, (dQ i (cfRealOuterMark31 F L)).2 = 0)
    (c : CFRealS2TangentAxes31 F) :
    cfRealS2MarkTangentOnLine31 F L (cfRealS2AlongOuter31 F Q dQ c) := by
  constructor
  · exact hQ
  · cases c with
    | inl i => rfl
    | inr i => exact hdQ i

theorem cfRealS2BoundaryEdge_insideZeroTangent31 (P : CFRealInnerVertex31 F → K × K)
    (Q : CFRealOuterVertex31 F → CFRealPointDirection31 K) (e : ↥G.arcs) (he : e.val ∈ F.inner) :
    cfRealS2BoundaryEdge31 F L (fun v => (P v,0)) Q e = 0 := by
  rw [cfRealS2BoundaryEdge31,dif_pos he]
  exact cfRealAmbientProp_zero31 _ _

theorem cfRealS2BoundaryEdge_outsideZeroTangent31 (P : CFRealInnerVertex31 F → CFRealPointDirection31 K)
    (Q : CFRealOuterVertex31 F → K × K) (e : ↥G.arcs) (he : e.val ∉ F.inner)
    (hQ : (Q (cfRealOuterMark31 F L)).2 = 0) :
    cfRealS2BoundaryEdge31 F L P (fun v => (Q v,0)) e = 0 := by
  have hq : cfRealS2MarkTangentOnLine31 F L (fun v => (Q v,0)) := ⟨hQ,rfl⟩
  rw [cfRealS2BoundaryEdge_actualOuterPair31 F L P _ e he hq]
  exact cfRealAmbientProp_zero31 _ _

theorem cfRealS2TangentInside_count31 (axes : ↥G.arcs ≃ CFRealS2TangentAxes31 F) :
    Fintype.card {j : ↥G.arcs // cfRealS2TangentInside31 F (axes j) = true} = F.innerdim := by
  let T := {j : ↥G.arcs // cfRealS2TangentInside31 F (axes j) = true}
  have h (j : T) : ∃ i : Fin F.innerdim, axes j.val = .inl i := by
    cases e : axes j.val with
    | inl i => exact ⟨i,rfl⟩
    | inr i =>
      have he := j.property
      rw [e] at he
      contradiction
  let k (i : Fin F.innerdim) : T := ⟨axes.symm (.inl i),by rw [Equiv.apply_symm_apply]; rfl⟩
  let e : T ≃ Fin F.innerdim :=
    { toFun := fun j => Classical.choose (h j),
      invFun := k,
      left_inv := by
        intro j
        apply Subtype.ext
        change axes.symm (.inl (Classical.choose (h j))) = j.val
        rw [← Classical.choose_spec (h j),Equiv.symm_apply_apply],
      right_inv := by
        intro i
        have e' := Classical.choose_spec (h (k i))
        change axes (axes.symm (.inl i)) = .inl (Classical.choose (h (k i))) at e'
        have hsame : (Sum.inl i : CFRealS2TangentAxes31 F) =
            .inl (Classical.choose (h (k i))) :=
          (axes.apply_symm_apply (Sum.inl i)).symm.trans e'
        exact (Sum.inl.inj hsame).symm }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

variable (P : CFRealInnerVertex31 F → K × K) (Q : CFRealOuterVertex31 F → K × K)
  (dP : Fin F.innerdim → CFRealInnerVertex31 F → K × K)
  (dQ : Fin F.outerdim → CFRealOuterVertex31 F → K × K)

def cfRealS2OriginalBoundaryMatrix31 (axes : ↥G.arcs ≃ CFRealS2TangentAxes31 F) :
    Matrix G.arcs G.arcs K :=
  Matrix.of fun e j => cfRealS2BoundaryEdge31 F L (cfRealS2AlongInner31 F P dP (axes j))
    (cfRealS2AlongOuter31 F Q dQ (axes j)) e

theorem cfRealS2OriginalBoundaryMatrix_separated31 (axes : ↥G.arcs ≃ CFRealS2TangentAxes31 F)
    (hQ : (Q (cfRealOuterMark31 F L)).2 = 0) (e j : ↥G.arcs)
    (hn : decide (e.val.1 ∈ F.aerials ∧ inside F.aerials F.grounds e.val.2) ≠
      cfRealS2TangentInside31 F (axes j)) :
    cfRealS2OriginalBoundaryMatrix31 F L P Q dP dQ axes e j = 0 := by
  have hmem : e.val ∈ F.inner ↔ e.val.1 ∈ F.aerials ∧ inside F.aerials F.grounds e.val.2 :=
    ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨e.property,h⟩⟩
  change cfRealS2BoundaryEdge31 F L (cfRealS2AlongInner31 F P dP (axes j))
    (cfRealS2AlongOuter31 F Q dQ (axes j)) e = 0
  cases hj : axes j with
  | inl i =>
    have he : e.val ∉ F.inner := by
      intro he
      apply hn
      rw [hj,decide_eq_true (hmem.mp he)]
      rfl
    exact cfRealS2BoundaryEdge_outsideZeroTangent31 F L _ Q e he hQ
  | inr i =>
    have he : e.val ∈ F.inner := by
      by_contra he
      apply hn
      rw [hj,decide_eq_false (fun h => he (hmem.mpr h))]
      rfl
    exact cfRealS2BoundaryEdge_insideZeroTangent31 F L P _ e he

#print axioms cfRealS2AlongOuter_mark31
#print axioms cfRealS2BoundaryEdge_insideZeroTangent31
#print axioms cfRealS2BoundaryEdge_outsideZeroTangent31
#print axioms cfRealS2TangentInside_count31
#print axioms cfRealS2OriginalBoundaryMatrix_separated31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
