import HigherReconstruction.HRMarkedCFOriginalCompactStokesArithmetic31
import HigherReconstruction.HRMarkedCFOriginalCodimWedgeExteriorOmission31
import Mathlib.Topology.Separation.Hausdorff

/-! The exterior integral in the actual compact Stokes packet does
not require its own vanishing input. Once the smooth compact form is
identified with the literal open CF wedge and its exterior density
is continuous, the original omission proof gives zero on the dense
interior and hence on the compact domain. This does not construct or
replace the compactification, outward orientation or boundary maps. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open FaceCensus Motion.Stokes.Configuration InteriorFace RealFace
open scoped Topology BigOperators Classical
universe z u
variable {K : Type z} [Field K] [LinearOrder K] [CharZero K] [TopologicalSpace K] [T2Space K]
variable {b m : ℕ} (G : Codim b m) {X : Type u} [TopologicalSpace X]

theorem cfOriginalCompactExteriorDensity_zero31 (j : OpenChart K b m → X) (dense : DenseRange j)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (frame : OpenChart K b m → Fin (G.arcs.card+1) → Chart K b m)
    (scale : OpenChart K b m → K) (density : X → K) (cont : Continuous density)
    (read : ∀ x, density (j x) =
      scale x * cfOriginalCodimWedgeExteriorByOmission31 G x.val edges (frame x)) :
    density = 0 := by
  have hc : IsClosed {a : X | density a = 0} := isClosed_eq cont continuous_const
  have hz : Set.range j ⊆ {a : X | density a = 0} := by
    rintro _ ⟨x,rfl⟩
    change density (j x) = 0
    rw [read x,cfOriginalCodimWedgeExteriorByOmission_zero31,mul_zero]
  funext x
  exact closure_minimal hz hc (dense x)

variable (D₂ : ∀ p : CFKontsevichOrderedS2Label31 b m,
    CFOriginalS2FaceInputs31 K (cfKontsevichOrderedS2ToRealFace31 G p))
variable (D₁ : ∀ p : CFOriginalOrderedS1Label31 b, CFOriginalS1FaceInputs31 K p.val G)

def cfOriginalCompactIntegralReadFromDensity31
    (j : OpenChart K b m → X) (dense : DenseRange j)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (frame : OpenChart K b m → Fin (G.arcs.card+1) → Chart K b m)
    (scale : OpenChart K b m → K) (density : X → K) (cont : Continuous density)
    (read : ∀ x, density (j x) =
      scale x * cfOriginalCodimWedgeExteriorByOmission31 G x.val edges (frame x))
    (J : (X → K) → K) (Jzero : J 0 = 0)
    (boundary : CFOriginalCompactBoundaryLabels31 b m → K)
    (stokes : letI := cfOriginalCompactBoundaryFintype31 b m
      J density = ∑ q, boundary q)
    (readS2 : ∀ p, boundary (.inl p) = cfOriginalCompactRawBoundary31 D₂ D₁ (.inl p))
    (readS1 : ∀ p, boundary (.inr p) = cfOriginalCompactRawBoundary31 D₂ D₁ (.inr p)) :
    CFOriginalCompactIntegralRead31 D₂ D₁ where
  exterior := J density
  boundary := boundary
  closed := by rw [cfOriginalCompactExteriorDensity_zero31 G j dense edges frame scale density cont read,Jzero]
  stokes := stokes
  readS2 := readS2
  readS1 := readS1

#print axioms cfOriginalCompactExteriorDensity_zero31
#print axioms cfOriginalCompactIntegralReadFromDensity31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
