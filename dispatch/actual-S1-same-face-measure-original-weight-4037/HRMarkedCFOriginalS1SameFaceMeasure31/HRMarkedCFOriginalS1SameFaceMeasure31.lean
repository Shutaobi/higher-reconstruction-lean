import HigherReconstruction.HRMarkedCFOriginalS1DegenerateFaces31
import HigherReconstruction.HRMarkedCFOriginalS1MeasuredOnlyPair31

/-! The same original S1 summand, in the actual labelled product
chart: positions, tangent arrays and parent column labels are
matched separately. Only the measure pullback, genuine Fubini and
published real planar integral statements are requested, not a
precomputed determinant or final normalized boundary weight. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {k : Type} [Field k]
  {b m : ℕ} {G : Codim b m} {S : Finset (Fin (b+1))}
set_option maxHeartbeats 1780000
set_option synthInstance.maxHeartbeats 170000

structure CFOriginalS1SameFaceMeasure31 (D : CFOriginalS1FaceInputs31 K S G) (A : Analytic K k) where
  frame : CFOriginalS1ChartFrame31 K S G
  chart : frame.inner × frame.outer → D.X
  axes : D.axes = frame.parentAxes
  innerPoints : ∀ z, D.P (chart z) = fun i => z.1.val.val (frame.innerLabels.symm i)
  outerPoints : ∀ z, D.Q (chart z) = fun i => point z.2.val (frame.outerVertex.symm i)
  innerTangents : ∀ z, D.dP (chart z) = fun j i => frame.direction z.1 j (frame.innerLabels.symm i)
  outerTangents : ∀ z, D.dQ (chart z) =
    fun j i => tangent (Pi.single (frame.outerAxes j) (1:K)) (frame.outerVertex.symm i)
  angularIntegral : (frame.inner → K) → K
  productIntegral : (frame.inner × frame.outer → K) → K
  integralMap : D.integral D.originalDensity = productIntegral (D.originalDensity ∘ chart)
  scalarPull : productIntegral (fun z => frame.rowSign * frame.factoredDensity z) =
    frame.rowSign * productIntegral frame.factoredDensity
  fubini : productIntegral frame.factoredDensity =
    angularIntegral frame.innerDensity * A.chart (b+1-S.card) m frame.outerDensity
  higherVanishing : 3≤S.card → angularIntegral frame.innerDensity = 0
  circlePeriod : S.card=2 → angularIntegral frame.innerDensity = A.τ
  outwardOnPair : S.card=2 → D.orient = -1

namespace CFOriginalS1SameFaceMeasure31
variable {D : CFOriginalS1FaceInputs31 K S G} {A : Analytic K k} (H : CFOriginalS1SameFaceMeasure31 D A)

theorem originalDensity_pull31 (z : H.frame.inner × H.frame.outer) :
    D.originalDensity (H.chart z) = H.frame.originalDensity z := by
  unfold CFOriginalS1FaceInputs31.originalDensity CFOriginalS1ChartFrame31.originalDensity
  rw [H.axes,H.innerPoints,H.outerPoints,H.innerTangents,H.outerTangents]

theorem originalValue_pullOnlyPair31 (hS : 2≤S.card) :
    D.originalValue A =
      if S.card=2 then A.scalar ((-1:K) * H.frame.rowSign) *
        (A.volumes (b+1-S.card) m).weight H.frame.outerGraph else 0 := by
  change A.scalar ((D.orient * D.integral D.originalDensity) / A.τ ^ G.arcs.card) = _
  have hPull : D.orient * D.integral D.originalDensity =
      D.orient * H.productIntegral H.frame.originalDensity :=
    congrArg (fun t => D.orient * t)
      (H.integralMap.trans (congrArg H.productIntegral (funext H.originalDensity_pull31)))
  exact H.frame.originalS1MeasuredOnlyTwoPoint31 A hS H.angularIntegral H.productIntegral
    (D.orient * D.integral D.originalDensity) D.orient hPull H.scalarPull H.fubini
    H.higherVanishing H.circlePeriod H.outwardOnPair

#print axioms originalDensity_pull31
#print axioms originalValue_pullOnlyPair31
end CFOriginalS1SameFaceMeasure31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
