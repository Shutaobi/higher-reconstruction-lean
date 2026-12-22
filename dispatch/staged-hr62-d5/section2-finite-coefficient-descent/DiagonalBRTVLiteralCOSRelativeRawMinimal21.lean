import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawInsertionRename21

/-! The original q.p.all_rows.minimal package on the degree-first
indexed same table. Square zero comes from the old bar square on the
literal preimage word, never from unit, support, or parity alone. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)
variable {m : Ops K S.labels.Label}

theorem relativeRawOps_grade21
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (w : List (Sigma (relativeRawDegreeIndex21 S))) (a : Sigma (relativeRawDegreeIndex21 S))
    (h : a ∈ (relativeRawOps21 S m w).support) :
    susp (relativeRawDegreeIndex21 S) a = degree (susp (relativeRawDegreeIndex21 S)) w + 1 := by
  have h' : a ∈ (Finsupp.mapDomain (relativeRawLabelEquiv21 S)
      (m (w.map (relativeRawLabelEquiv21 S).symm))).support := h
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h')
  have hd := relativeRawRename_degree21 S (w.map (relativeRawLabelEquiv21 S).symm)
  rw [relativeRawRename_preimage21 S w] at hd
  rw [relativeRawLabelEquiv_degree21 S b,hd]
  exact st.minimal.grade _ _ hb

theorem relativeRawOps_minimal21 (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m) :
    ContactDescent.Small.Minimal (susp (relativeRawDegreeIndex21 S)) (relativeRawOps21 S m) where
  empty := by
    change Finsupp.mapDomain (relativeRawLabelEquiv21 S) (m []) = 0
    rw [st.minimal.empty,Finsupp.mapDomain_zero]
  unary := relativeRawOps_unary21 S st
  grade := relativeRawOps_grade21 S st
  square w := by
    let u := w.map (relativeRawLabelEquiv21 S).symm
    let rho := relativeRawRenameWords21 S K
    let B := insertionBar S.labels.degree m
    let C := insertionBar (susp (relativeRawDegreeIndex21 S)) (relativeRawOps21 S m)
    have hword : rho (word u) = word w :=
      (relativeRawRenameWords_word21 S K u).trans
        (congrArg (word (k:=K)) (relativeRawRename_preimage21 S w))
    have hc (x : Words K S.labels.Label) : rho (B x) = C (rho x) :=
      LinearMap.congr_fun (relativeRawInsertionBar_rename21 S K m) x
    change C (C (word w)) = 0
    calc
      _ = C (C (rho (word u))) := by rw [hword]
      _ = rho (B (B (word u))) := by rw [← hc (word u), ← hc (B (word u))]
      _ = 0 := (congrArg rho (st.minimal.square u)).trans (map_zero rho)

#print axioms relativeRawOps_grade21
#print axioms relativeRawOps_minimal21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
