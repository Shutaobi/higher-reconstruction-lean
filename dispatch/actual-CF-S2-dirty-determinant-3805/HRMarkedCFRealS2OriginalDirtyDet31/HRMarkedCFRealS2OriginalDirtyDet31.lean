import HigherReconstruction.HRMarkedCFRealS2OriginalBoundaryMatrix31
import HigherReconstruction.HRMarkedCFRealS2ActualDirtyRows31

/-! Actual dirty S2 face determinant vanishes on the original
product-chart formula. Every assumption is an elementary shape
requirement of the same chart (the chosen outer mark is real);
no arbitrary row-zero or Fubini witness is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)
variable (P : CFRealInnerVertex31 F → K × K) (Q : CFRealOuterVertex31 F → K × K)
  (dP : Fin F.innerdim → CFRealInnerVertex31 F → K × K)
  (dQ : Fin F.outerdim → CFRealOuterVertex31 F → K × K)
set_option maxHeartbeats 1500000

theorem cfRealS2OriginalBoundaryMatrix_zeroOfDirty31 (axes : ↥G.arcs ≃ CFRealS2TangentAxes31 F)
    (hQ : (Q (cfRealOuterMark31 F L)).2 = 0)
    (hdQ : ∀ i, (dQ i (cfRealOuterMark31 F L)).2 = 0)
    (bad : ¬ F.Clean) : (cfRealS2OriginalBoundaryMatrix31 F L P Q dP dQ axes).det = 0 := by
  let M := cfRealS2OriginalBoundaryMatrix31 F L P Q dP dQ axes
  change M.det = 0
  by_cases hn : F.inner.card = F.innerdim
  · by_cases e : ∃ i : G.arcs, F.escapes i
    · obtain ⟨i,hi⟩ := e
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      exact cfRealS2BoundaryEdge_escapeZero31 F L _ _
        (cfRealS2AlongOuter_mark31 F L Q dQ hQ hdQ (axes j)) i hi
    · have hp : ¬ ∀ i j : G.arcs, F.parallel i j → i = j :=
        fun h => bad ⟨hn,fun i hi => e ⟨i,hi⟩,h⟩
      have d : ∃ i j : G.arcs, F.parallel i j ∧ i ≠ j := by push_neg at hp; exact hp
      obtain ⟨i,j,hij,ne⟩ := d
      apply Matrix.det_zero_of_row_eq ne
      funext c
      exact cfRealS2BoundaryEdge_parallelSame31 F L _ _
        (cfRealS2AlongOuter_mark31 F L Q dQ hQ hdQ (axes c)) i j hij
  · apply actual_degree_vanish G F.aerials F.grounds M
      (fun j => cfRealS2TangentInside31 F (axes j)) _
      (cfRealS2OriginalBoundaryMatrix_separated31 F L P Q dP dQ axes hQ)
    rw [cfRealS2TangentInside_count31 F axes]
    exact hn

#print axioms cfRealS2OriginalBoundaryMatrix_zeroOfDirty31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
