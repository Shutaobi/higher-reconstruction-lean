import HigherReconstruction.DiagonalSection31DROriginalHochEvenOmegaOneMixedMaps31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneBinaryCoefficientRead31
import HigherReconstruction.HRFormsActualOps

/-! Identify the old interval quotient as the actual per-cut
coefficient carrier.  The coefficient maps are identity linear maps
on the original windows, expressed only at the correct frozen grade. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

def nativeHochEvenMixedRightCoords31 (P : Palette k I) (W m : ℕ) :
    let A := hochOps P W
    let B := A.pair 0 (-1)
    (B.left.G m →ₗ[k] Trunc P .even (W:ℤ) 1 m) ×
      (B.right.G m →ₗ[k] Trunc P .even (W:ℤ) 0 m) ×
      (B.out.G m →ₗ[k] Trunc P .even (W:ℤ) 1 m) :=
  ⟨LinearMap.id, LinearMap.id, LinearMap.id⟩

def nativeHochEvenMixedLeftCoords31 (P : Palette k I) (W m : ℕ) :
    let A := hochOps P W
    let B := A.pair (-1) 0
    (B.left.G m →ₗ[k] Trunc P .even (W:ℤ) 0 m) ×
      (B.right.G m →ₗ[k] Trunc P .even (W:ℤ) 1 m) ×
      (B.out.G m →ₗ[k] Trunc P .even (W:ℤ) 1 m) :=
  ⟨LinearMap.id, LinearMap.id, LinearMap.id⟩

theorem nativeHochEvenMixedRightCoords_intertwine31 (P : Palette k I) (W m : ℕ) :
    let A := hochOps P W
    let B := A.pair 0 (-1)
    let c := nativeHochEvenMixedRightCoords31 P W m
    ∀ (v : B.left.G m) (u : B.right.G m),
      c.2.2 (B.raw m v u) = IntervalQuotient.b P .even (W:ℤ) 1 0 m (c.1 v) (c.2.1 u) := by
  intro A B c v u
  change (normalizedPair (P:=P) W 0 (-1)).raw m v u =
    IntervalQuotient.b P .even (W:ℤ) 1 0 m v u
  rw [nativeHochEvenOmegaOne_muR31]
  rfl

theorem nativeHochEvenMixedLeftCoords_intertwine31 (P : Palette k I) (W m : ℕ) :
    let A := hochOps P W
    let B := A.pair (-1) 0
    let c := nativeHochEvenMixedLeftCoords31 P W m
    ∀ (u : B.left.G m) (v : B.right.G m),
      c.2.2 (B.raw m u v) =
        (Weight.χ k (-1:ℤ) • IntervalQuotient.b P .even (W:ℤ) 0 1 m) (c.1 u) (c.2.1 v) := by
  intro A B c u v
  change (normalizedPair (P:=P) W (-1) 0).raw m u v =
    (Weight.χ k (-1:ℤ) • IntervalQuotient.b P .even (W:ℤ) 0 1 m) u v
  rw [nativeHochEvenOmegaOne_muL31]
  rfl

#print axioms nativeHochEvenMixedRightCoords31
#print axioms nativeHochEvenMixedLeftCoords31
#print axioms nativeHochEvenMixedRightCoords_intertwine31
#print axioms nativeHochEvenMixedLeftCoords_intertwine31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
