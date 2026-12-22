import HigherReconstruction.HRMarkedCFOriginalS2MeasuredGroupedTau31
import HigherReconstruction.HRMarkedCFOriginalS2ChartColumnTauSum31

/-! The original measured clean S2 branch now reads the actual
same coloured parent tau, not another normalized coefficient.
The original analytic chart pullback/Fubini remain exactly the
inputs of the already verified measured factorization. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.CFOriginalS2FaceInputs31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarCoderivation
open FaceCensus Motion.Stokes.Configuration RealFace
open Motion.Stokes.Configuration.Cross Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open HigherReconstruction.OddRoof.DiscChart
open scoped BigOperators Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [OrderClosedTopology K] [T2Space K]
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b m : ℕ} {G : Codim b m} {F : RealFace G} (D : CFOriginalS2FaceInputs31 K F)
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 210000

omit [IsStrictOrderedRing K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
    [OrderClosedTopology K] [T2Space K] [CharZero k] in
theorem originalCFScalarSameRow_sign31 (A : Analytic K k) (z : ℤˣ) (v : K) :
    ((z:ℤ):k) * A.scalar (v * ((z:ℤ):K)) = A.scalar v := by
  rcases Int.units_eq_one_or z with w | w
  · simp [w]
  · simp [w]

theorem originalCleanChartTau_measured31 (A : Analytic K k) (h : F.Clean)
    (C : Local.CFRealFaceActualColumns31 F (cfActualRealFaceLabels31 F) h D.originalLocal31)
    (H : CFRealActualGraphFaceChart31 F h D.originalLocal31 C) (law : CFChartConstMul31 A)
    (pull : D.originalLocal31.integrate (fun x => (D.originalLocal31.rows x).det) =
      cfRealActualIteratedIntegral31 F h A ((fun x => (D.originalLocal31.rows x).det) ∘ H.chart))
    (P : Palette k I) (s : Axis b I → ℕ) (small : Small s) (c : ↥G.arcs → Option I)
    (x : Inputs (CFOriginalS2InnerVertex31 F) k I) (y : Inputs (CFOriginalS2OuterVertex31 F) k I)
    (d : CFOriginalS2InnerVertex31 F → Angle.Pair) (e : CFOriginalS2OuterVertex31 F → Angle.Pair)
    (hx : ∀ v, Angle.Hom (x v) (d v)) (hy : ∀ v, Angle.Hom (y v) (e v)) :
    let L := cfActualRealFaceLabels31 F
    let S := originalInnerCF31 F L h
    let T := originalOuterCF31 F L h
    let cc := (cfOriginalS2ColourSplit31 F L h I) c
    let g := cfOriginalS2ChartColumnOrd31 F L h D.originalLocal31 C
    let d' := fun v => (cfOriginalS2MergedInput31 F L d e v).1
    let orient := A.scalar (koszulSign K F.exponent)
    let W := orient * ((S.weight A * (cfActualFactorOccurrences31 S cc.1 : k)) *
      (T.weight A * (cfActualFactorOccurrences31 T cc.2 : k)))
    D.originalValue A • cfOriginalS2OutsideChoiceSum31 F L h (fun u =>
      cfActualArcFixedColourWeight31 P s d' (cfOriginalS2MergedInput31 F L x y)
        (cfOriginalS2RefilledColouredOrder31 F L h g u c)) =
      if ∀ q r, cfOriginalS2ParentSiteCount31 c q r = s (q,r) then
        Weight.χ k (cfOriginalS2FactorResidualPhase31 F L h s cc.1 cc.2 d e) •
          W • cfOriginalS2OutsideChoiceSum31 F L h (fun u =>
            originalS2SignedRefillSummand31 P L h c x y d
              ((cfOriginalS2OutsideColourChoicesEquiv31 F L h cc.2).symm u))
      else 0 := by
  dsimp only
  let L := cfActualRealFaceLabels31 F
  let S := originalInnerCF31 F L h
  let T := originalOuterCF31 F L h
  let cc := (cfOriginalS2ColourSplit31 F L h I) c
  let z := Equiv.Perm.sign (Local.cfRealActualRowPermutation31 F L h D.originalLocal31 C)
  let v := koszulSign K F.exponent
  let M := (S.weight A * (cfActualFactorOccurrences31 S cc.1 : k)) *
    (T.weight A * (cfActualFactorOccurrences31 T cc.2 : k))
  let B := cfOriginalS2OutsideChoiceSum31 F L h (fun u =>
    originalS2SignedRefillSummand31 P L h c x y d
      ((cfOriginalS2OutsideColourChoicesEquiv31 F L h cc.2).symm u))
  let q := Weight.χ k (cfOriginalS2FactorResidualPhase31 F L h s cc.1 cc.2 d e)
  have hT := cfOriginalS2ChartColumnTauSum_sign31 F L h D.originalLocal31 C P s
    (fun v => (cfOriginalS2MergedInput31 F L d e v).1) (cfOriginalS2MergedInput31 F L x y) small c
  rw [hT]
  rw [smul_comm (D.originalValue A) ((z:ℤ):k)]
  have hM := originalCleanGroupedTau_measured31 D A h C H law pull P s c x y d e hx hy
  dsimp only at hM
  rw [hM]
  by_cases hc : ∀ q r, cfOriginalS2ParentSiteCount31 c q r = s (q,r)
  · simp only [if_pos hc]
    change ((z:ℤ):k) • q • ((A.scalar (v * ((z:ℤ):K)) * M) • B) =
      q • ((A.scalar v * M) • B)
    have hz := originalCFScalarSameRow_sign31 A z v
    have hc' : ((z:ℤ):k) * (q * (A.scalar (v * ((z:ℤ):K)) * M)) =
        q * (A.scalar v * M) := by
      calc
        _ = q * ((((z:ℤ):k) * A.scalar (v * ((z:ℤ):K))) * M) := by ring
        _ = _ := by rw [hz]
    simp only [smul_smul,hc']
  · simp only [if_neg hc,smul_zero]

#print axioms originalCFScalarSameRow_sign31
#print axioms originalCleanChartTau_measured31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.CFOriginalS2FaceInputs31
