import HigherReconstruction.HRMarkedCFOriginalS1ActualFactors31
import HigherReconstruction.HRMarkedCFOriginalS1ContractedEndpoints31

/-! Complete S1 boundary inputs before the degree/simple split. The
same original matrix (no substitute outer graph) has zero weight
when the original planar degree is wrong, or a genuine outside
contraction repeats a labelled edge. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ} (S : Finset (Fin (b+1))) (G : Codim b m)
set_option maxHeartbeats 1540000

theorem cfOriginalS1BoundaryMatrix_duplicateOuter31
    (idx : Axes S.card ≃ ↥(internal G S ∅))
    (outside : Fin (CFOriginalS1OuterArity31 (m:=m) S) ≃ CFOriginalS1OutsideArcs31 S G)
    (axes : ↥G.arcs ≃ CFOriginalS1ProductAxes31 S m)
    (P : ↥S → K × K) (Q : CFOriginalS1OutsideVertex31 S m → K × K)
    (dP : Axes S.card → ↥S → K × K)
    (dQ : Fin (CFOriginalS1OuterArity31 (m:=m) S) → CFOriginalS1OutsideVertex31 S m → K × K)
    (bad : ¬Function.Injective (cfOriginalS1ContractedEndpoints31 S G)) :
    (cfOriginalS1BoundaryMatrix31 S G P Q dP dQ axes).det = 0 := by
  rw [cfOriginalS1BoundaryMatrix_factor31 S G P Q dP dQ
      (cfOriginalS1ActualRowOrder31 S G idx outside).symm axes
      (cfOriginalS1ActualRowOrder_case31 S G idx outside),
    cfOriginalS1BoundaryOuterMatrix_read31 S G idx outside axes P Q dP dQ,
    cfOriginalS1ContractedRows_duplicate31 S G outside Q dQ bad,mul_zero,mul_zero]

structure CFOriginalS1FaceInputs31 (K : Type z) [Field K] (S : Finset (Fin (b+1))) (G : Codim b m) where
  X : Type z
  axes : ↥G.arcs ≃ CFOriginalS1ProductAxes31 S m
  P : X → ↥S → K × K
  Q : X → CFOriginalS1OutsideVertex31 S m → K × K
  dP : X → Axes S.card → ↥S → K × K
  dQ : X → Fin (CFOriginalS1OuterArity31 (m:=m) S) → CFOriginalS1OutsideVertex31 S m → K × K
  orient : K
  integral : (X → K) → K
  zero_integral : integral 0 = 0

namespace CFOriginalS1FaceInputs31
variable {S G} (D : CFOriginalS1FaceInputs31 K S G)

def originalDensity (x : D.X) : K :=
  (cfOriginalS1BoundaryMatrix31 S G (D.P x) (D.Q x) (D.dP x) (D.dQ x) D.axes).det

variable [LinearOrder K] {k : Type} [Field k]

def originalValue (A : Analytic K k) : k :=
  A.scalar ((D.orient * D.integral D.originalDensity) / A.τ ^ G.arcs.card)

theorem originalValue_wrongDegree31 (A : Analytic K k) (bad : (internal G S ∅).card ≠ 2*S.card-3) :
    D.originalValue A = 0 := by
  have h : D.originalDensity = 0 := funext fun x =>
    cfOriginalS1BoundaryMatrix_degreeZero31 S G D.axes (D.P x) (D.Q x) (D.dP x) (D.dQ x) bad
  rw [originalValue,h,D.zero_integral,mul_zero,zero_div,map_zero]

theorem originalValue_duplicateOuter31 (A : Analytic K k)
    (idx : Axes S.card ≃ ↥(internal G S ∅))
    (outside : Fin (CFOriginalS1OuterArity31 (m:=m) S) ≃ CFOriginalS1OutsideArcs31 S G)
    (bad : ¬Function.Injective (cfOriginalS1ContractedEndpoints31 S G)) :
    D.originalValue A = 0 := by
  have h : D.originalDensity = 0 := funext fun x =>
    cfOriginalS1BoundaryMatrix_duplicateOuter31 S G idx outside D.axes (D.P x) (D.Q x) (D.dP x) (D.dQ x) bad
  rw [originalValue,h,D.zero_integral,mul_zero,zero_div,map_zero]

#print axioms cfOriginalS1BoundaryMatrix_duplicateOuter31
#print axioms originalValue_wrongDegree31
#print axioms originalValue_duplicateOuter31
end CFOriginalS1FaceInputs31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
