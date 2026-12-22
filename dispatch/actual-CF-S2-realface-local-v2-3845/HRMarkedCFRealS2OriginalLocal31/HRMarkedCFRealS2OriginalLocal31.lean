import HigherReconstruction.HRMarkedCFRealS2OriginalDirtyDet31

/-! The exact all-Type-(a) boundary restriction of the original graph
gives the frozen RealFace.Local on the same chosen domain and measure.
Its column count, support separation, escaping-edge and parallel-row
conditions are theorems of the original rows, not external inputs. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)
variable (X : Type z) (axes : ↥G.arcs ≃ CFRealS2TangentAxes31 F)
  (P : X → CFRealInnerVertex31 F → K × K) (Q : X → CFRealOuterVertex31 F → K × K)
  (dP : X → Fin F.innerdim → CFRealInnerVertex31 F → K × K)
  (dQ : X → Fin F.outerdim → CFRealOuterVertex31 F → K × K)
  (hq : ∀ x, (Q x (cfRealOuterMark31 F L)).2 = 0)
  (hdq : ∀ x j, (dQ x j (cfRealOuterMark31 F L)).2 = 0)
  (integral : (X → K) → K) (h0 : integral 0 = 0)
set_option maxHeartbeats 1540000

def cfRealS2OriginalLocal31 : F.Local (K:=K) where
  X := X
  integrate := integral
  zero_integral := h0
  rows x := cfRealS2OriginalBoundaryMatrix31 F L (P x) (Q x) (dP x) (dQ x) axes
  column j := cfRealS2TangentInside31 F (axes j)
  count := cfRealS2TangentInside_count31 F axes
  separated x i j h :=
    cfRealS2OriginalBoundaryMatrix_separated31 F L (P x) (Q x) (dP x) (dQ x) axes (hq x) i j h
  real_source_zero x i j h :=
    cfRealS2BoundaryEdge_escapeZero31 F L _ _
      (cfRealS2AlongOuter_mark31 F L (Q x) (dQ x) (hq x) (hdq x) (axes j)) i h
  same_pair x i j c h :=
    cfRealS2BoundaryEdge_parallelSame31 F L _ _
      (cfRealS2AlongOuter_mark31 F L (Q x) (dQ x) (hq x) (hdq x) (axes c)) i j h

theorem cfRealS2OriginalLocal_rows31 (x : X) :
    (cfRealS2OriginalLocal31 F L X axes P Q dP dQ hq hdq integral h0).rows x =
      cfRealS2OriginalBoundaryMatrix31 F L (P x) (Q x) (dP x) (dQ x) axes := rfl

variable [LinearOrder K] {k : Type} [Field k]

theorem cfRealS2OriginalLocal_value31 (A : Analytic K k) :
    (cfRealS2OriginalLocal31 F L X axes P Q dP dQ hq hdq integral h0).value A =
      A.scalar ((HigherReconstruction.BarCoderivation.koszulSign K F.exponent * integral (fun x =>
        (cfRealS2OriginalBoundaryMatrix31 F L (P x) (Q x) (dP x) (dQ x) axes).det)) /
          A.τ ^ G.arcs.card) := rfl

theorem cfRealS2OriginalLocal_discard31 (A : Analytic K k) (bad : ¬ F.Clean) :
    (cfRealS2OriginalLocal31 F L X axes P Q dP dQ hq hdq integral h0).value A = 0 := by
  rw [cfRealS2OriginalLocal_value31]
  have h : (fun x => (cfRealS2OriginalBoundaryMatrix31 F L (P x) (Q x) (dP x) (dQ x) axes).det) = 0 :=
    funext fun x => cfRealS2OriginalBoundaryMatrix_zeroOfDirty31 F L
      (P x) (Q x) (dP x) (dQ x) axes (hq x) (hdq x) bad
  rw [h,h0,mul_zero,zero_div,map_zero]

#print axioms cfRealS2OriginalLocal_rows31
#print axioms cfRealS2OriginalLocal_value31
#print axioms cfRealS2OriginalLocal_discard31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
