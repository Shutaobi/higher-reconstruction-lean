import HigherReconstruction.HRMarkedCFOriginalS1ChartDensity31

/-! Exact original S1 measure readback after its verified determinant
calculation. The only analytic inputs are the same oriented face
pullback, scalar linearity on that particular density, and Fubini
on the corresponding real factors. The chart-domain, graph and
normalization equalities are proved, not folded into that input. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace.CFOriginalS1ChartFrame31
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {k : Type} [Field k]
  {b m : ℕ} {G : Codim b m} {S : Finset (Fin (b+1))} (D : CFOriginalS1ChartFrame31 K S G)
  (A : Analytic K k)
set_option maxHeartbeats 1720000
set_option synthInstance.maxHeartbeats 160000

theorem integral_face_exponent31 (hS : 2≤S.card) :
    G.arcs.card = (2*S.card-3) + Fintype.card (Slot (b+1-S.card) m) := by
  rw [← cfOriginalS1OuterArity_slotCard31 (m:=m) S,CFOriginalS1OuterArity31]
  have h₁ := (cfOriginalS1FaceDimensions_marked31 (m:=m) S hS).2
  rw [h₁]
  have hg := G.card
  rw [Angle.dimension] at hg
  omega

theorem originalDensity_measure31
    (I : (D.inner → K) → K) (P : (D.inner × D.outer → K) → K)
    (hScale : P (fun z => D.rowSign * D.factoredDensity z) = D.rowSign * P D.factoredDensity)
    (hFubini : P D.factoredDensity = I D.innerDensity * A.chart (b+1-S.card) m D.outerDensity) :
    P D.originalDensity = D.rowSign * (I D.innerDensity * A.chart (b+1-S.card) m D.outerDensity) := by
  have h : D.originalDensity = fun z => D.rowSign * D.factoredDensity z :=
    funext (D.originalDensity_factor31)
  rw [h,hScale,hFubini]

theorem originalFaceNormalizedProduct31 (hS : 2≤S.card)
    (I : (D.inner → K) → K) (P : (D.inner × D.outer → K) → K) (face orient : K)
    (hPullback : face = orient * P D.originalDensity)
    (hScale : P (fun z => D.rowSign * D.factoredDensity z) = D.rowSign * P D.factoredDensity)
    (hFubini : P D.factoredDensity = I D.innerDensity * A.chart (b+1-S.card) m D.outerDensity) :
    A.scalar (face / A.τ ^ G.arcs.card) =
      A.scalar (orient * D.rowSign) * A.scalar (I D.innerDensity / A.τ ^ (2*S.card-3)) *
        (A.volumes (b+1-S.card) m).weight D.outerGraph := by
  rw [hPullback,D.originalDensity_measure31 A I P hScale hFubini,
    integral_face_exponent31 (m:=m) (G:=G) (S:=S) hS,pow_add,Measure.weight]
  change A.scalar ((orient * (D.rowSign * (I D.innerDensity *
      A.chart (b+1-S.card) m D.outerDensity))) /
        (A.τ ^ (2*S.card-3) * A.τ ^ Fintype.card (Slot (b+1-S.card) m))) =
    A.scalar (orient * D.rowSign) * A.scalar (I D.innerDensity / A.τ ^ (2*S.card-3)) *
      A.scalar (A.chart (b+1-S.card) m D.outerDensity / A.τ ^ Fintype.card (Slot (b+1-S.card) m))
  rw [← map_mul,← map_mul]
  congr 1
  simp only [div_eq_mul_inv,mul_inv]
  ring

#print axioms integral_face_exponent31
#print axioms originalDensity_measure31
#print axioms originalFaceNormalizedProduct31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace.CFOriginalS1ChartFrame31
