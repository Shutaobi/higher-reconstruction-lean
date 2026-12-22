import HigherReconstruction.HRMarkedCFRealActualIteratedFace31
import HigherReconstruction.HRMarkedCFRealActualProductFromContinuous31
import HigherReconstruction.HRMarkedCFActualGroundRankRelative31

/-! Same original clean face, rather than an arbitrary product
functional: once the original unsigned face integral is identified
with its iterated product-chart reading, separation is proved.
The outward-normal sign uses the literal rank of the new real
point (AMM I.2.2 convention); the graph row permutation remains a
different factor. The global chart and its analytical pullback
are explicit inputs, not consequences of the local matrix limit. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical
universe z
variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

theorem cfRealActualAMMExponent31 : F.exponent =
    ((cfRealExactGroundMark31 F).val:ℤ) * F.grounds.card +
      (cfRealExactGroundMark31 F).val + F.grounds.card := by
  simp only [RealFace.exponent,cfRealExactGroundMark_rank31]

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
  [OrderTopology K] [DenselyOrdered K] [NoMinOrder K] [T2Space K]
  {k : Type} [Field k]
variable (h : F.Clean) (V : F.Local (K:=K)) (A : Analytic K k)

abbrev cfRealActualIteratedIntegral31
    (f : CFRealActualLabeledProductDomain31 (K:=K) F h → K) : K :=
  cfFactorIteratedIntegral31 A (cfRealNearInner31 F h) (cfRealNearOuter31 F h) f

def cfRealActualIntegralsFromIterated31
    (C : Local.CFRealFaceActualColumns31 F (cfActualRealFaceLabels31 F) h V)
    (D : CFRealActualCompactChart31 F h V C) (law : CFChartConstMul31 A)
    (pull : V.integrate (fun x => (V.rows x).det) =
      cfRealActualIteratedIntegral31 F h A ((fun x => (V.rows x).det) ∘ D.chart)) :
    CFRealActualChartIntegrals31 F (cfActualRealFaceLabels31 F) h V A C :=
  cfRealActualIntegralsFromCompactChart31 F h V A C D (cfRealActualIteratedIntegral31 F h A)
    pull (cfFactorIteratedIntegral_neg31 A (cfRealNearInner31 F h) (cfRealNearOuter31 F h) _)
    (cfFactorIteratedIntegral_product31 A (cfRealNearInner31 F h) (cfRealNearOuter31 F h) law _ _)

theorem cfRealActualSelectedIterated_value31
    (C : Local.CFRealFaceActualColumns31 F (cfActualRealFaceLabels31 F) h V)
    (D : CFRealActualCompactChart31 F h V C) (law : CFChartConstMul31 A)
    (pull : V.integrate (fun x => (V.rows x).det) =
      cfRealActualIteratedIntegral31 F h A ((fun x => (V.rows x).det) ∘ D.chart)) :
    V.value A =
      A.scalar (HigherReconstruction.BarCoderivation.koszulSign K
        (((cfRealExactGroundMark31 F).val:ℤ) * F.grounds.card +
          (cfRealExactGroundMark31 F).val + F.grounds.card) *
        (Equiv.Perm.sign (Local.cfRealActualRowPermutation31 F (cfActualRealFaceLabels31 F) h V C) : ℤ)) *
      (cfRealNearInner31 F h).weight A * (cfRealNearOuter31 F h).weight A := by
  rw [← cfRealActualAMMExponent31 F]
  exact cfRealActualSelectedFace_value31 F (cfActualRealFaceLabels31 F) h V A C
    (cfRealActualIntegralsFromIterated31 F h V A C D law pull)

#print axioms cfRealActualAMMExponent31
#print axioms cfRealActualIntegralsFromIterated31
#print axioms cfRealActualSelectedIterated_value31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
