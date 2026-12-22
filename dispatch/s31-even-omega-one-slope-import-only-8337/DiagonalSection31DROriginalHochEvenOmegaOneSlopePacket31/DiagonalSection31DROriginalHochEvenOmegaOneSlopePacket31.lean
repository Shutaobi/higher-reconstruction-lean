import HigherReconstruction.DiagonalSection31DROriginalHochEvenOmegaOnePacketRight31
import HigherReconstruction.DiagonalSection31DROriginalHochEvenOmegaOnePacketLeft31
import HigherReconstruction.DiagonalSection31DROriginalHochEvenOmegaOneHorizontalAt31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneSlopePacket31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneVerticalAt31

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

def nativeHochEvenOmegaOne_slopePacketProp31 (P : Palette k I) (W : ℕ)
    (z : DR.Hochschild.chain P .even (W:ℤ) 1 × DR.Hochschild.chain P .even (W:ℤ) 0)
    (m : ℕ) : Prop :=
  let A := hochOps P W
  let X : A.Zero 1 := A.omegaWireCoords31 z
  let V := Trunc P .even (W:ℤ) 1 m
  let U := Trunc P .even (W:ℤ) 0 m
  let D : U →ₗ[k] V := IntervalQuotient.d P .even (W:ℤ) 0 m
  let R : V →ₗ[k] U →ₗ[k] V := IntervalQuotient.b P .even (W:ℤ) 1 0 m
  let L : U →ₗ[k] V →ₗ[k] V := Weight.χ k (-1:ℤ) • IntervalQuotient.b P .even (W:ℤ) 0 1 m
  let x : V ⊗[k] Polynomial k := z.1.val m
  let y : U ⊗[k] Polynomial k := z.2.val m
  let y₁ := (A.D 0).omegaSignedOddAt31 z.2 m
  Line.OmegaOneSlopePacket31 D R L x y y₁
    ((A.horizontal X 1).val m) ((A.vertical X 1).val m)
    ((A.term X 1 0).val m) ((A.term X 1 1).val m) ((A.curv X 1).val m)


theorem nativeHochEvenOmegaOne_slopePacket31 (P : Palette k I) (W : ℕ)
    (z : DR.Hochschild.chain P .even (W:ℤ) 1 × DR.Hochschild.chain P .even (W:ℤ) 0)
    (m : ℕ) : nativeHochEvenOmegaOne_slopePacketProp31 P W z m := by
  let A := hochOps P W
  let X : A.Zero 1 := A.omegaWireCoords31 z
  exact
    { sum_read := A.omegaOne_curvCut_read31 X m
      horizontal_read := nativeHochEvenOmegaOne_horizontalAt31 P W z m
      vertical_read := A.omegaWireCoords_verticalAt31 z m
      right_read := nativeHochEvenMixedRight_packetRead31 P W z m
      left_read := nativeHochEvenMixedLeft_packetRead31 P W z m
      odd_read := (A.D 0).omegaSignedOddAt_eq_neg31 z.2 m
      swap := nativeHochEvenOmegaOne_shiftedSwap31 P W m }

#print axioms nativeHochEvenOmegaOne_slopePacketProp31
#print axioms nativeHochEvenOmegaOne_slopePacket31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
