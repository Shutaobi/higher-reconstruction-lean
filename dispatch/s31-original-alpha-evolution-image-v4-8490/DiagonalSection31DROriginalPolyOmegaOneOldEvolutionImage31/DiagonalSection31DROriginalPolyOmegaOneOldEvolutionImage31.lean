import HigherReconstruction.DiagonalSection31DROriginalOmegaOneCutEvolution31
import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneSlopeResidualCut31

/-! The degree-one curvature of the actual original source interval is
the image of its polynomial evolution residual at the same window.
This is an equality of the installed cut values before an iff, a
homotopy restriction, or a total MC subtype is elaborated. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
open HigherReconstruction.OddRoof.CompletedInterval (bracket)
open scoped TensorProduct
variable {k V U : Type} [Field k] [CharZero k]
  [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]

/-- The previously displayed source slope residual, elaborated once on
abstract tensors before instantiating the actual finite polyvector window. -/
def sourceOmegaOnePolynomialResidual31
    (R : V →ₗ[k] U →ₗ[k] V) (x : V ⊗[k] Polynomial k)
    (y : U ⊗[k] Polynomial k) : V ⊗[k] Polynomial k :=
  Polynomial.derivative.lTensor V x - bracket R x y

private theorem sourceOmegaOneCanonicalResidualImage31
    (R : V →ₗ[k] U →ₗ[k] V) (L : U →ₗ[k] V →ₗ[k] V)
    (h : ∀ v u, L u v = R v u)
    (x : V ⊗[k] Polynomial k) (y : U ⊗[k] Polynomial k) :
    let x₀ := (polyPiece31 k).lTensor V x
    let y₁ := -((dpolyPiece31 k).lTensor U y)
    (dpoly31 k).lTensor V (Polynomial.derivative.lTensor V x) +
      (2:k)⁻¹ • (binary 1 (-1) 0 1 R x₀ y₁ + binary 1 0 1 0 L y₁ x₀) =
      (dpoly31 k).lTensor V
        (Polynomial.derivative.lTensor V x - bracket R x y) := by
  have e := cut_evolution_residual31 (0 : U →ₗ[k] V) R L h x y
  simpa only [LinearMap.rTensor_zero, LinearMap.zero_apply, zero_add, vertical_even_tensor31] using e

theorem sourceOmegaOneResidualImage_ofReads31
    (R : V →ₗ[k] U →ₗ[k] V) (L : U →ₗ[k] V →ₗ[k] V)
    (h : ∀ v u, L u v = R v u)
    (x : V ⊗[k] Polynomial k) (y : U ⊗[k] Polynomial k)
    (y₁ : U ⊗[k] ↥(piece k 1 1)) (T B₀ B₁ C : V ⊗[k] Forms k 1)
    (hc : C = T + (2:k)⁻¹ • (B₀ + B₁))
    (hv : T = (dpoly31 k).lTensor V (Polynomial.derivative.lTensor V x))
    (h₀ : B₀ = binary 1 (-1) 0 1 R ((polyPiece31 k).lTensor V x) y₁)
    (h₁ : B₁ = binary 1 0 1 0 L y₁ ((polyPiece31 k).lTensor V x))
    (hy : y₁ = -((dpolyPiece31 k).lTensor U y)) :
    C = (dpoly31 k).lTensor V (sourceOmegaOnePolynomialResidual31 R x y) := by
  rw [hc, hv, h₀, h₁, hy]
  exact sourceOmegaOneCanonicalResidualImage31 R L h x y

#print axioms sourceOmegaOneResidualImage_ofReads31
end HigherReconstruction.HRForms.Line

namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativePolyOmegaOne_oldEvolutionImage31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ) :
    let A := polyOps k o W
    let X : A.Zero 1 := A.omegaWireCoords31 z
    let V := Weight.Trunc k I W 1 m
    let U := Weight.Trunc k I W 0 m
    let R : V →ₗ[k] U →ₗ[k] V := DR.Vectors.op o k W 1 0 m
    let x : V ⊗[k] Polynomial k := z.1.val m
    let y : U ⊗[k] Polynomial k := z.2.val m
    let M : (V ⊗[k] Polynomial k) →ₗ[k] (V ⊗[k] Forms k 1) := (Line.dpoly31 k).lTensor V
    let residual : V ⊗[k] Polynomial k :=
      @Line.sourceOmegaOnePolynomialResidual31 k V U _ _ _ _ _ R x y
    (A.curv X 1).val m = M residual := by
  intro A X V U R x y M residual
  let L : U →ₗ[k] V →ₗ[k] V := Weight.χ k (-1:ℤ) • DR.Vectors.op o k W 0 1 m
  let y₁ := (A.D 0).omegaSignedOddAt31 z.2 m
  have hB := nativePolyOmegaOne_mixedCutFixed31 o W z m
  have e := Line.sourceOmegaOneResidualImage_ofReads31 (k:=k) (V:=V) (U:=U) R L
    (nativePolyOmegaOne_shiftedSwap31 o W m) x y y₁ ((A.vertical X 1).val m)
    ((A.term X 1 0).val m) ((A.term X 1 1).val m) ((A.curv X 1).val m)
    (nativePolyOmegaOne_slopeResidualCut31 o W z m)
    (nativePolyOmegaOne_verticalAt31 (o:=o) z m) hB.1 hB.2
    ((A.D 0).omegaSignedOddAt_eq_neg31 z.2 m)
  change (A.curv X 1).val m = M residual
  exact e

#print axioms nativePolyOmegaOne_oldEvolutionImage31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
