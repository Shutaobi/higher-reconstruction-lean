import HigherReconstruction.HRMarkedCFRealGroundIterated31
import HigherReconstruction.HRMarkedCFRealActualCompactIterated31

/-! The two genuine ground-only clean boundary cases of the original
face composition are discharged without graph-chart scalar-linearity.
The chart pullback is the same original analytic input as in the
nonzero-dimensional pair; there is no independent Fubini field. -/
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
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

def cfRealActualGroundIntegrals31
    (C : Local.CFRealFaceActualColumns31 F (cfActualRealFaceLabels31 F) h V)
    (D : CFRealActualCompactChart31 F h V C)
    (z : F.aerials.card = 0 ∨ b+1-F.aerials.card = 0)
    (pull : V.integrate (fun x => (V.rows x).det) =
      cfRealActualIteratedIntegral31 F h A ((fun x => (V.rows x).det) ∘ D.chart)) :
    CFRealActualChartIntegrals31 F (cfActualRealFaceLabels31 F) h V A C :=
  cfRealActualIntegralsFromCompactChart31 F h V A C D (cfRealActualIteratedIntegral31 F h A)
    pull (cfFactorIteratedIntegral_neg31 A (cfRealNearInner31 F h) (cfRealNearOuter31 F h) _)
    (cfFactorNoAerial_product31 A (cfRealNearInner31 F h) (cfRealNearOuter31 F h) z)

theorem cfRealActualSelectedGround_value31
    (C : Local.CFRealFaceActualColumns31 F (cfActualRealFaceLabels31 F) h V)
    (D : CFRealActualCompactChart31 F h V C)
    (z : F.aerials.card = 0 ∨ b+1-F.aerials.card = 0)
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
    (cfRealActualGroundIntegrals31 F h V A C D z pull)

#print axioms cfRealActualGroundIntegrals31
#print axioms cfRealActualSelectedGround_value31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
