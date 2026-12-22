import HigherReconstruction.DiagonalSection31DROriginalHochEvenOmegaOneSlopeCoordinates31
import HigherReconstruction.DiagonalSection31DROriginalHochEvenOmegaOneHorizontalAt31

/-! The target slope's typed comparison surface. Its two coefficient
interfaces are identity maps on the original quotients; no new choice
of coefficients, form, or interval appears in the packet. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativeHochEvenMixedLeft_packetRead31 (P : Palette k I) (W : ℕ)
    (z : DR.Hochschild.chain P .even (W:ℤ) 1 × DR.Hochschild.chain P .even (W:ℤ) 0)
    (m : ℕ) :
    let A := hochOps P W
    let V := Trunc P .even (W:ℤ) 1 m
    let U := Trunc P .even (W:ℤ) 0 m
    let L : U →ₗ[k] V →ₗ[k] V := Weight.χ k (-1:ℤ) • IntervalQuotient.b P .even (W:ℤ) 0 1 m
    let x₀ := (Line.polyPiece31 k).lTensor V (z.1.val m)
    let y₁ := (A.D 0).omegaSignedOddAt31 z.2 m
    (A.term (A.omegaWireCoords31 z) 1 1).val m =
      HRForms.binary (A:=U) (B:=V) (C:=V) 1 0 1 0 L y₁ x₀ := by
  intro A V U L x₀ y₁
  let B := A.pair (-1) 0
  let c := nativeHochEvenMixedLeftCoords31 P W m
  have hmap := nativeHochEvenMixedLeftCoords_intertwine31 P W m
  have e := Line.binary_fixedCoefficient_read31 c.1 c.2.1 c.2.2 (B.raw m) L hmap 0 1 0 y₁ x₀
  have h : (A.term (A.omegaWireCoords31 z) 1 1).val m = HRForms.binary 1 0 1 0 (B.raw m) y₁ x₀ :=
    (A.omegaWireCoords_mixedAt31 z m).2
  refine h.trans ?_
  change (LinearMap.id : V →ₗ[k] V).rTensor (Forms k 1) (HRForms.binary 1 0 1 0 (B.raw m) y₁ x₀) =
    HRForms.binary (A:=U) (B:=V) (C:=V) 1 0 1 0 L
      ((LinearMap.id : U →ₗ[k] U).rTensor (piece k 1 1) y₁)
      ((LinearMap.id : V →ₗ[k] V).rTensor (piece k 1 0) x₀) at e
  simpa only [LinearMap.rTensor_id, LinearMap.id_apply] using e

#print axioms nativeHochEvenMixedLeft_packetRead31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
