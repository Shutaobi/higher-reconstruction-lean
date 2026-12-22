import HigherReconstruction.HRMarkedCFOriginalS1MeasuredRead31

/-! The named Kontsevich §6.6 input and the actual circle period act
on the original proper-pair density of the whole C'_r for this same
first edge, not a synthetic slice. The internal degree/normalization
reduces the actual measured S1 weight to exactly its two-point term. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace.CFOriginalS1ChartFrame31
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {k : Type} [Field k]
  {b m : ℕ} {G : Codim b m} {S : Finset (Fin (b+1))} (D : CFOriginalS1ChartFrame31 K S G)
  (A : Analytic K k)
set_option maxHeartbeats 1500000

theorem originalS1MeasuredOnlyTwoPoint31 (hS : 2≤S.card)
    (I : (D.inner → K) → K) (P : (D.inner × D.outer → K) → K) (face orient : K)
    (hPullback : face = orient * P D.originalDensity)
    (hScale : P (fun z => D.rowSign * D.factoredDensity z) = D.rowSign * P D.factoredDensity)
    (hFubini : P D.factoredDensity = I D.innerDensity * A.chart (b+1-S.card) m D.outerDensity)
    (hKontsevich : 3≤S.card → I D.innerDensity = 0)
    (hActualCirclePeriod : S.card=2 → I D.innerDensity = A.τ)
    (hOutward : S.card=2 → orient = -1) :
    A.scalar (face / A.τ ^ G.arcs.card) =
      if S.card=2 then A.scalar ((-1:K) * D.rowSign) *
        (A.volumes (b+1-S.card) m).weight D.outerGraph else 0 := by
  rw [D.originalFaceNormalizedProduct31 A hS I P face orient hPullback hScale hFubini]
  by_cases h : S.card=2
  · have d : 2*S.card-3 = 1 := by omega
    rw [if_pos h,hOutward h,hActualCirclePeriod h,d,pow_one,div_self A.nonzero,map_one,mul_one]
  · have h' : 3≤S.card := by omega
    rw [if_neg h,hKontsevich h',zero_div,map_zero,mul_zero,zero_mul]

#print axioms originalS1MeasuredOnlyTwoPoint31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace.CFOriginalS1ChartFrame31
