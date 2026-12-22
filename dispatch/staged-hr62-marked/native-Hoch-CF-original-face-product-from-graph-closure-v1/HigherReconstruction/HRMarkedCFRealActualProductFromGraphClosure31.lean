import HigherReconstruction.HRMarkedCFRealActualPrintedGraphClosure31
import HigherReconstruction.HRMarkedCFRealActualCompactIterated31
import HigherReconstruction.HRMarkedCFRealGroundIterated31

/-! The actual selected chart product needs only the original
boundary point's membership in the closure of the genuine printed
matrix graph, rather than a separately supplied matrix extension.
Pullback to the literal source chart remains the analytic input.
The exact two density integrals and orientation use the same graph. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [OrderClosedTopology K] [T2Space K]
  {k : Type} [Field k]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
  (V : F.Local (K:=K)) (A : Analytic K k)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 165000

def cfRealActualInPrintedClosure31 (p : CFRealActualPrintedGraphCarrier31 (K:=K) F h) : Prop :=
  letI : TopologicalSpace ((cfRealNearInner31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearInner31 F h)
  letI : TopologicalSpace ((cfRealNearOuter31 F h).X (K:=K)) :=
    cfRealActualFactorTopology31 (K:=K) (cfRealNearOuter31 F h)
  letI : TopologicalSpace (Matrix (CFRealActualNearAxis31 F h) (CFRealActualNearAxis31 F h) K) :=
    cfEntrywiseMatrixTopology31 (CFRealActualNearAxis31 F h) K
  p ∈ closure (cfRealActualJointPrintedGraph31 (K:=K) F h)

structure CFRealActualGraphFaceChart31
    (C : Local.CFRealFaceActualColumns31 F (cfActualRealFaceLabels31 F) h V) where
  chart : CFRealActualLabeledProductDomain31 (K:=K) F h → V.X
  comesFromPrinted : ∀ p : CFRealActualLabeledProductDomain31 (K:=K) F h,
    cfRealActualInPrintedClosure31 F h
      ((p,(0,0)),(V.rows (chart p)).submatrix (cfRealActualAxes31 F (cfActualRealFaceLabels31 F) h) C.axes)

theorem cfRealActualGraphFaceChart_rows31
    (C : Local.CFRealFaceActualColumns31 F (cfActualRealFaceLabels31 F) h V)
    (D : CFRealActualGraphFaceChart31 F h V C) (p : CFRealActualLabeledProductDomain31 (K:=K) F h) :
    (V.rows (D.chart p)).submatrix (cfRealActualAxes31 F (cfActualRealFaceLabels31 F) h) C.axes =
      cfRealActualNormalizedBoundaryRows31 F (cfActualRealFaceLabels31 F) h p.1 p.2 :=
  cfRealActualJointPrintedGraph_zero_unique31 F h p.1 p.2 _ (D.comesFromPrinted p)

def cfRealActualGraphFaceIntegrals31
    (C : Local.CFRealFaceActualColumns31 F (cfActualRealFaceLabels31 F) h V)
    (D : CFRealActualGraphFaceChart31 F h V C) (law : CFChartConstMul31 A)
    (pull : V.integrate (fun x => (V.rows x).det) =
      cfRealActualIteratedIntegral31 F h A ((fun x => (V.rows x).det) ∘ D.chart)) :
    CFRealActualChartIntegrals31 F (cfActualRealFaceLabels31 F) h V A C where
  chart := D.chart
  integral := cfRealActualIteratedIntegral31 F h A
  pullback := pull
  negative := cfFactorIteratedIntegral_neg31 A (cfRealNearInner31 F h) (cfRealNearOuter31 F h) _
  sameRows x y := cfRealActualGraphFaceChart_rows31 F h V C D (x,y)
  fubini := cfFactorIteratedIntegral_product31 A (cfRealNearInner31 F h) (cfRealNearOuter31 F h) law _ _

def cfRealActualGroundGraphFaceIntegrals31
    (C : Local.CFRealFaceActualColumns31 F (cfActualRealFaceLabels31 F) h V)
    (D : CFRealActualGraphFaceChart31 F h V C) (z : F.aerials.card = 0 ∨ b+1-F.aerials.card = 0)
    (pull : V.integrate (fun x => (V.rows x).det) =
      cfRealActualIteratedIntegral31 F h A ((fun x => (V.rows x).det) ∘ D.chart)) :
    CFRealActualChartIntegrals31 F (cfActualRealFaceLabels31 F) h V A C where
  chart := D.chart
  integral := cfRealActualIteratedIntegral31 F h A
  pullback := pull
  negative := cfFactorIteratedIntegral_neg31 A (cfRealNearInner31 F h) (cfRealNearOuter31 F h) _
  sameRows x y := cfRealActualGraphFaceChart_rows31 F h V C D (x,y)
  fubini := cfFactorNoAerial_product31 A (cfRealNearInner31 F h) (cfRealNearOuter31 F h) z

#print axioms cfRealActualGraphFaceChart_rows31
#print axioms cfRealActualGraphFaceIntegrals31
#print axioms cfRealActualGroundGraphFaceIntegrals31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
