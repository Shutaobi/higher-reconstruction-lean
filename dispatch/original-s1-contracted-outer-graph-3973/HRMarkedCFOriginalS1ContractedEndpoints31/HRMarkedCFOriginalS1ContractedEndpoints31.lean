import HigherReconstruction.HRMarkedCFOriginalS1ActualFactors31

/-! In the original S1 outside factor, a parent source in the cluster
becomes the genuine new aerial marker, never a ground label. If two
original outside arcs have the same labelled contracted endpoints,
their actual rows (and hence the determinant) agree/vanish. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open FaceCensus Motion.Stokes.Configuration ParametricFace
open scoped Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ} (A : Finset (Fin (b+1))) (G : Codim b m)
set_option maxHeartbeats 1550000

def cfOriginalS1OuterAerial31 (i : Fin (b+1)) : CFOriginalS1OuterLabels31 A :=
  if h : i ∈ A then .inr () else .inl ⟨i,h⟩

theorem cfOriginalS1OuterAerial_read31 (i : Fin (b+1)) :
    cfOriginalS1DecodeOuter31 (m:=m) A (.inl i) = .inl (cfOriginalS1OuterAerial31 A i) := by
  by_cases h : i ∈ A
  · simp [cfOriginalS1DecodeOuter31,cfOriginalS1OuterAerial31,cfOriginalS1AerialMark31,h]
  · simp [cfOriginalS1DecodeOuter31,cfOriginalS1OuterAerial31,h]

def cfOriginalS1ContractedEndpoints31 (e : CFOriginalS1OutsideArcs31 A G) :
    CFOriginalS1OuterLabels31 A × CFOriginalS1OutsideVertex31 A m :=
  (cfOriginalS1OuterAerial31 A e.val.val.1,cfOriginalS1DecodeOuter31 A e.val.val.2)

theorem cfOriginalS1ContractedEndpoints_proper31 (e : CFOriginalS1OutsideArcs31 A G) :
    (cfOriginalS1ContractedEndpoints31 A G e).2 ≠ .inl (cfOriginalS1ContractedEndpoints31 A G e).1 := by
  have h := cfOriginalS1OriginalOutsideArc_proper31 A e.val e.property
  rw [cfOriginalS1OuterAerial_read31] at h
  exact h

theorem cfOriginalS1ContractedRows_same31
    (outIdx : Fin (CFOriginalS1OuterArity31 (m:=m) A) ≃ CFOriginalS1OutsideArcs31 A G)
    (Q : CFOriginalS1OutsideVertex31 A m → K × K)
    (dQ : Fin (CFOriginalS1OuterArity31 (m:=m) A) → CFOriginalS1OutsideVertex31 A m → K × K)
    (i j : Fin (CFOriginalS1OuterArity31 (m:=m) A))
    (he : cfOriginalS1ContractedEndpoints31 A G (outIdx i) =
      cfOriginalS1ContractedEndpoints31 A G (outIdx j)) :
    cfOriginalS1ContractedRows31 A G outIdx Q dQ i = cfOriginalS1ContractedRows31 A G outIdx Q dQ j := by
  have h₁ : cfOriginalS1OuterAerial31 A (outIdx i).val.val.1 =
      cfOriginalS1OuterAerial31 A (outIdx j).val.val.1 := congrArg Prod.fst he
  have h₂ : cfOriginalS1DecodeOuter31 A (outIdx i).val.val.2 =
      cfOriginalS1DecodeOuter31 A (outIdx j).val.val.2 := congrArg Prod.snd he
  funext c
  change cfOriginalS1OuterEntry31 A Q dQ (outIdx i).val.val c =
    cfOriginalS1OuterEntry31 A Q dQ (outIdx j).val.val c
  simp only [cfOriginalS1OuterEntry31,cfOriginalS1OuterAerial_read31,h₁,h₂]

theorem cfOriginalS1ContractedRows_duplicate31
    (outIdx : Fin (CFOriginalS1OuterArity31 (m:=m) A) ≃ CFOriginalS1OutsideArcs31 A G)
    (Q : CFOriginalS1OutsideVertex31 A m → K × K)
    (dQ : Fin (CFOriginalS1OuterArity31 (m:=m) A) → CFOriginalS1OutsideVertex31 A m → K × K)
    (h : ¬ Function.Injective (cfOriginalS1ContractedEndpoints31 A G)) :
    (cfOriginalS1ContractedRows31 A G outIdx Q dQ).det = 0 := by
  have h' : ∃ e f, cfOriginalS1ContractedEndpoints31 A G e = cfOriginalS1ContractedEndpoints31 A G f ∧ e ≠ f := by
    unfold Function.Injective at h
    push_neg at h
    exact h
  obtain ⟨e,f,he,hne⟩ := h'
  apply Matrix.det_zero_of_row_eq (fun h => hne (outIdx.symm.injective h))
  apply cfOriginalS1ContractedRows_same31
  simpa only [Equiv.apply_symm_apply] using he

#print axioms cfOriginalS1OuterAerial_read31
#print axioms cfOriginalS1ContractedEndpoints_proper31
#print axioms cfOriginalS1ContractedRows_same31
#print axioms cfOriginalS1ContractedRows_duplicate31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
