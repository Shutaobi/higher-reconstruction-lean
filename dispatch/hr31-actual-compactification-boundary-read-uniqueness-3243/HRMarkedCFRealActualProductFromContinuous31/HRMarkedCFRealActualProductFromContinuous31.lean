import HigherReconstruction.HRMarkedCFRealActualCompactReadUniqueness31
import HigherReconstruction.HRMarkedCFRealActualSelectedFace31

/-! A precise smaller Phase-1 geometric input: continuous realization
of the actual compactified chart, with literal printed readback away
from its boundary and literal evaluation at its face. The product
block/equality is a conclusion by uniqueness, not a field of this
geometric witness. Integration change of variables/Fubini stay named. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
  [OrderTopology K] [DenselyOrdered K] [NoMinOrder K] [T2Space K]
  {k : Type} [Field k]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (V : F.Local (K:=K)) (A : Analytic K k)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

abbrev CFRealActualLabeledProductDomain31 :=
  CFRealOriginalProductDomain31 (K:=K) F (cfActualRealFaceLabels31 F) h

structure CFRealActualCompactChart31
    (C : Local.CFRealFaceActualColumns31 F (cfActualRealFaceLabels31 F) h V) where
  chart : CFRealActualLabeledProductDomain31 (K:=K) F h → V.X
  localForm : CFRealActualLabeledProductDomain31 (K:=K) F h →
    (K × K) → Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K
  atFace : ∀ (p : CFRealActualLabeledProductDomain31 (K:=K) F h), localForm p (0,0) =
    (V.rows (chart p)).submatrix (cfRealActualAxes31 F (cfActualRealFaceLabels31 F) h) C.axes
  continuous : ∀ (p : CFRealActualLabeledProductDomain31 (K:=K) F h),
    letI : TopologicalSpace (Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K) :=
      cfEntrywiseMatrixTopology31 (CFRealActualNearAxis31 F h) K
    ContinuousAt (localForm p) ((0,0):K × K)
  actualPrinted : ∀ (p : CFRealActualLabeledProductDomain31 (K:=K) F h),
    ∃ δ : K, 0<δ ∧
      ∃ near : ∀ s, 0<s → s<δ → cfRealActualRawGaps31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
        p.1 p.2 (cfRealExactGroundMark31 F) s,
      ∀ (t : K × K) (ht : 0<t.1) (hlt : t.1<δ),
        localForm p t = cfRealActualPositivePrintedMatrix31 F h p.1 p.2 t ht (near t.1 ht hlt)

theorem cfRealActualCompactChart_reads31 (C : Local.CFRealFaceActualColumns31 F (cfActualRealFaceLabels31 F) h V)
    (D : CFRealActualCompactChart31 F h V C) (p : CFRealActualLabeledProductDomain31 (K:=K) F h) :
    (V.rows (D.chart p)).submatrix (cfRealActualAxes31 F (cfActualRealFaceLabels31 F) h) C.axes =
      cfRealActualNormalizedBoundaryRows31 F (cfActualRealFaceLabels31 F) h p.1 p.2 := by
  obtain ⟨δ,hd,near,he⟩ := D.actualPrinted p
  exact (D.atFace p).symm.trans
    (cfRealActualCompactRead_unique31 F h p.1 p.2 δ hd near (D.localForm p) (D.continuous p) he)

def cfRealActualIntegralsFromCompactChart31
    (C : Local.CFRealFaceActualColumns31 F (cfActualRealFaceLabels31 F) h V)
    (D : CFRealActualCompactChart31 F h V C)
    (I : (CFRealActualLabeledProductDomain31 (K:=K) F h → K) → K)
    (pull : V.integrate (fun x => (V.rows x).det) = I ((fun x => (V.rows x).det) ∘ D.chart))
    (neg : I (-(fun p => (cfRealNearInner31 F h).density p.1 * (cfRealNearOuter31 F h).density p.2)) =
      -I (fun p => (cfRealNearInner31 F h).density p.1 * (cfRealNearOuter31 F h).density p.2))
    (fubini : I (fun p => (cfRealNearInner31 F h).density p.1 * (cfRealNearOuter31 F h).density p.2) =
      (cfRealNearInner31 F h).integral A (cfRealNearInner31 F h).density *
        (cfRealNearOuter31 F h).integral A (cfRealNearOuter31 F h).density) :
    CFRealActualChartIntegrals31 F (cfActualRealFaceLabels31 F) h V A C where
  chart := D.chart
  integral := I
  pullback := pull
  negative := neg
  sameRows x y := cfRealActualCompactChart_reads31 F h V C D (x,y)
  fubini := fubini

#print axioms cfRealActualCompactChart_reads31
#print axioms cfRealActualIntegralsFromCompactChart31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
