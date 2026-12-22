import HigherReconstruction.HRMarkedCFOriginalS2CleanSum31
import HigherReconstruction.HRMarkedCFRealActualProductFromGraphClosure31
import HigherReconstruction.HRMarkedCFRealActualSelectedFace31

/-! The same actual all-S2 Clean-sum term now reads the verified
original two-factor weights, using the same computed original Local
and the actual printed graph closure. The remaining compact
chart measure pullback is kept explicit. No alternate Local is
used for the clean term of the finite sum. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.CFOriginalS2FaceInputs31
open FaceCensus Motion.Stokes.Configuration RealFace
open HigherReconstruction.BarCoderivation
open scoped Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {b m : ℕ} {G : Codim b m}
  {F : RealFace G} (D : CFOriginalS2FaceInputs31 K F)
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 185000

abbrev originalLocal31 : F.Local (K:=K) :=
  cfRealS2OriginalLocal31 F D.labels D.X D.axes D.P D.Q D.dP D.dQ
    D.mark D.tangentMark D.integral D.zero_integral

def originalActualColumns31 (L : F.Labels) (h : F.Clean)
    (li : (cfRealInnerActualGraph31 F L h).Axis ≃ Fin F.innerdim)
    (lo : (cfRealOuterActualGraph31 F L h).Axis ≃ Fin F.outerdim) :
    Local.CFRealFaceActualColumns31 F L h D.originalLocal31 where
  axes := (Equiv.sumCongr li lo).trans D.axes.symm
  inner i := by
    change cfRealS2TangentInside31 F (D.axes (D.axes.symm (.inl (li i)))) = true
    simp only [Equiv.apply_symm_apply,cfRealS2TangentInside31,Sum.elim_inl]
  outer i := by
    change cfRealS2TangentInside31 F (D.axes (D.axes.symm (.inr (lo i)))) = false
    simp only [Equiv.apply_symm_apply,cfRealS2TangentInside31,Sum.elim_inr]

variable [IsStrictOrderedRing K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
  [OrderClosedTopology K] [T2Space K] {k : Type} [Field k] (A : Analytic K k)

theorem originalCleanValue_fromPrintedClosure31 (h : F.Clean)
    (C : Local.CFRealFaceActualColumns31 F (cfActualRealFaceLabels31 F) h D.originalLocal31)
    (H : CFRealActualGraphFaceChart31 F h D.originalLocal31 C) (law : CFChartConstMul31 A)
    (pull : D.originalLocal31.integrate (fun x => (D.originalLocal31.rows x).det) =
      cfRealActualIteratedIntegral31 F h A ((fun x => (D.originalLocal31.rows x).det) ∘ H.chart)) :
    D.originalValue A =
      A.scalar (koszulSign K F.exponent *
        (Equiv.Perm.sign (Local.cfRealActualRowPermutation31 F (cfActualRealFaceLabels31 F) h
          D.originalLocal31 C) : ℤ)) *
        (cfRealInnerActualGraph31 F (cfActualRealFaceLabels31 F) h).weight A *
        (cfRealOuterActualGraph31 F (cfActualRealFaceLabels31 F) h).weight A :=
  cfRealActualSelectedFace_value31 F (cfActualRealFaceLabels31 F) h D.originalLocal31 A C
    (cfRealActualGraphFaceIntegrals31 F h D.originalLocal31 A C H law pull)

theorem originalGroundCleanValue_fromPrintedClosure31 (h : F.Clean)
    (C : Local.CFRealFaceActualColumns31 F (cfActualRealFaceLabels31 F) h D.originalLocal31)
    (H : CFRealActualGraphFaceChart31 F h D.originalLocal31 C)
    (z : F.aerials.card=0 ∨ b+1-F.aerials.card=0)
    (pull : D.originalLocal31.integrate (fun x => (D.originalLocal31.rows x).det) =
      cfRealActualIteratedIntegral31 F h A ((fun x => (D.originalLocal31.rows x).det) ∘ H.chart)) :
    D.originalValue A =
      A.scalar (koszulSign K F.exponent *
        (Equiv.Perm.sign (Local.cfRealActualRowPermutation31 F (cfActualRealFaceLabels31 F) h
          D.originalLocal31 C) : ℤ)) *
        (cfRealInnerActualGraph31 F (cfActualRealFaceLabels31 F) h).weight A *
        (cfRealOuterActualGraph31 F (cfActualRealFaceLabels31 F) h).weight A :=
  cfRealActualSelectedFace_value31 F (cfActualRealFaceLabels31 F) h D.originalLocal31 A C
    (cfRealActualGroundGraphFaceIntegrals31 F h D.originalLocal31 A C H z pull)

#print axioms originalActualColumns31
#print axioms originalCleanValue_fromPrintedClosure31
#print axioms originalGroundCleanValue_fromPrintedClosure31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.CFOriginalS2FaceInputs31
