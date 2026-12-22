import HigherReconstruction.DiagonalSection31DROriginalOmegaOneSlopePacket31
import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneEvolutionReads31

/-! The source cut supplies the checked finite Ω₁ slope packet. On
these same original source wires the horizontal operator is the zero
map; the signed vertical and mixed reads are unchanged. This proves
the concrete packet, without elaborating its output polynomial
equation or the heavy derivative tensor subtraction. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

def nativePolyOmegaOne_slopePacketProp31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ) : Prop :=
  let A := polyOps k o W
  let X : A.Zero 1 := A.omegaWireCoords31 z
  let V := Weight.Trunc k I W 1 m
  let U := Weight.Trunc k I W 0 m
  let D : U →ₗ[k] V := 0
  let R : V →ₗ[k] U →ₗ[k] V := DR.Vectors.op o k W 1 0 m
  let L : U →ₗ[k] V →ₗ[k] V := Weight.χ k (-1:ℤ) • DR.Vectors.op o k W 0 1 m
  let x : V ⊗[k] Polynomial k := z.1.val m
  let y : U ⊗[k] Polynomial k := z.2.val m
  let y₁ := (A.D 0).omegaSignedOddAt31 z.2 m
  Line.OmegaOneSlopePacket31 (k:=k) (V:=V) (U:=U) D R L x y y₁
    ((A.horizontal X 1).val m) ((A.vertical X 1).val m)
    ((A.term X 1 0).val m) ((A.term X 1 1).val m) ((A.curv X 1).val m)

theorem nativePolyOmegaOne_slopePacket31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ) :
    nativePolyOmegaOne_slopePacketProp31 o W z m := by
  let A := polyOps k o W
  let X : A.Zero 1 := A.omegaWireCoords31 z
  let V := Weight.Trunc k I W 1 m
  let U := Weight.Trunc k I W 0 m
  let D : U →ₗ[k] V := 0
  let y₁ := (A.D 0).omegaSignedOddAt31 z.2 m
  have hh : (A.horizontal X 1).val m =
      D.rTensor (Forms k 1) ((piece k 1 1).subtype.lTensor U y₁) := by
    rw [show D = 0 from rfl, LinearMap.rTensor_zero, LinearMap.zero_apply]
    exact nativePolyOmegaOne_horizontalZeroAt31 o W z m
  have hm := nativePolyOmegaOne_mixedCutFixed31 o W z m
  exact
    { sum_read := A.omegaOne_curvCut_read31 X m
      horizontal_read := hh
      vertical_read := nativePolyOmegaOne_verticalAt31 (o:=o) z m
      right_read := hm.1
      left_read := hm.2
      odd_read := (A.D 0).omegaSignedOddAt_eq_neg31 z.2 m
      swap := nativePolyOmegaOne_shiftedSwap31 o W m }

#print axioms nativePolyOmegaOne_slopePacketProp31
#print axioms nativePolyOmegaOne_slopePacket31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
