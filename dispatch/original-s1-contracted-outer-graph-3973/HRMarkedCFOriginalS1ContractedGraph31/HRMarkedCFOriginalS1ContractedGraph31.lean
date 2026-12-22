import HigherReconstruction.HRMarkedCFOriginalS1ContractedEndpoints31

/-! Whenever the actual outside contraction is simple, it defines the
literal original CF Graph on the genuine positive-affine quotient.
The resulting unnormalized top chart density is the same outer block. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open FaceCensus Motion.Stokes.Configuration ParametricFace
open scoped Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ} (A : Finset (Fin (b+1))) (G : Codim b m)
set_option maxHeartbeats 1600000

theorem cfOriginalS1OuterArity_slotCard31 :
    CFOriginalS1OuterArity31 (m:=m) A = Fintype.card (Slot (b+1-A.card) m) := by
  rw [CFOriginalS1OuterArity31,cfOriginalS1OuterLabels_card31,Angle.dimension]
  omega

abbrev cfOriginalS1OuterVertexEquiv31 (L : Fin (b+1-A.card+1) ≃ CFOriginalS1OuterLabels31 A) :
    Vertex (b+1-A.card) m ≃ CFOriginalS1OutsideVertex31 A m :=
  Equiv.sumCongr L (Equiv.refl _)

variable (L : Fin (b+1-A.card+1) ≃ CFOriginalS1OuterLabels31 A)
  (outIdx : Fin (CFOriginalS1OuterArity31 (m:=m) A) ≃ CFOriginalS1OutsideArcs31 A G)
  (ord : Fin (CFOriginalS1OuterArity31 (m:=m) A) ≃ Slot (b+1-A.card) m)

def cfOriginalS1ContractedGraph31
    (hs : Function.Injective (cfOriginalS1ContractedEndpoints31 A G)) : Graph (b+1-A.card) m where
  src e := L.symm (cfOriginalS1ContractedEndpoints31 A G (outIdx (ord.symm e))).1
  dst e := (cfOriginalS1OuterVertexEquiv31 (m:=m) A L).symm
    (cfOriginalS1ContractedEndpoints31 A G (outIdx (ord.symm e))).2
  proper e he := by
    let p := cfOriginalS1ContractedEndpoints31 A G (outIdx (ord.symm e))
    have hh : (cfOriginalS1OuterVertexEquiv31 (m:=m) A L).symm p.2 = .inl (L.symm p.1) := he
    have hh' := congrArg (cfOriginalS1OuterVertexEquiv31 (m:=m) A L) hh
    rw [Equiv.apply_symm_apply] at hh'
    have hr : (cfOriginalS1OuterVertexEquiv31 (m:=m) A L) (.inl (L.symm p.1)) = .inl p.1 := by
      change Sum.inl (L (L.symm p.1)) = .inl p.1
      rw [Equiv.apply_symm_apply]
    exact cfOriginalS1ContractedEndpoints_proper31 A G (outIdx (ord.symm e)) (hh'.trans hr)
  simple := by
    intro e f h
    apply ord.symm.injective
    apply outIdx.injective
    apply hs
    exact Prod.ext (L.symm.injective (congrArg Prod.fst h))
      ((cfOriginalS1OuterVertexEquiv31 (m:=m) A L).symm.injective (congrArg Prod.snd h))

theorem cfOriginalS1ContractedGraph_rows31
    (hs : Function.Injective (cfOriginalS1ContractedEndpoints31 A G))
    (x : Chart K (b+1-A.card) m) :
    cfOriginalS1ContractedRows31 A G outIdx
      (fun v => point x ((cfOriginalS1OuterVertexEquiv31 A L).symm v))
      (fun j v => tangent (Pi.single (ord j) (1:K)) ((cfOriginalS1OuterVertexEquiv31 A L).symm v)) =
      ((cfOriginalS1ContractedGraph31 A G L outIdx ord hs).rows x).submatrix ord ord := by
  ext i j
  let p := cfOriginalS1ContractedEndpoints31 A G (outIdx i)
  let W := cfOriginalS1OuterVertexEquiv31 (m:=m) A L
  let H := cfOriginalS1ContractedGraph31 A G L outIdx ord hs
  have hs' : H.src (ord i) = L.symm p.1 := by
    change L.symm (cfOriginalS1ContractedEndpoints31 A G (outIdx (ord.symm (ord i)))).1 = _
    rw [Equiv.symm_apply_apply]
  have ht' : H.dst (ord i) = W.symm p.2 := by
    change W.symm (cfOriginalS1ContractedEndpoints31 A G (outIdx (ord.symm (ord i)))).2 = _
    rw [Equiv.symm_apply_apply]
  change cfOriginalS1OuterEntry31 A (fun v => point x (W.symm v))
      (fun j v => tangent (Pi.single (ord j) 1) (W.symm v)) (outIdx i).val.val j =
    form x (Pi.single (ord j) 1) (H.src (ord i)) (H.dst (ord i))
  rw [hs',ht',cfOriginalS1OuterEntry31,cfOriginalS1OuterAerial_read31]
  rfl

theorem cfOriginalS1ContractedGraph_det31
    (hs : Function.Injective (cfOriginalS1ContractedEndpoints31 A G))
    (x : Chart K (b+1-A.card) m) :
    (cfOriginalS1ContractedRows31 A G outIdx
      (fun v => point x ((cfOriginalS1OuterVertexEquiv31 A L).symm v))
      (fun j v => tangent (Pi.single (ord j) (1:K)) ((cfOriginalS1OuterVertexEquiv31 A L).symm v))).det =
      ((cfOriginalS1ContractedGraph31 A G L outIdx ord hs).rows x).det := by
  rw [cfOriginalS1ContractedGraph_rows31 A G L outIdx ord hs,Matrix.det_submatrix_equiv_self]

#print axioms cfOriginalS1OuterArity_slotCard31
#print axioms cfOriginalS1ContractedGraph31
#print axioms cfOriginalS1ContractedGraph_rows31
#print axioms cfOriginalS1ContractedGraph_det31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
