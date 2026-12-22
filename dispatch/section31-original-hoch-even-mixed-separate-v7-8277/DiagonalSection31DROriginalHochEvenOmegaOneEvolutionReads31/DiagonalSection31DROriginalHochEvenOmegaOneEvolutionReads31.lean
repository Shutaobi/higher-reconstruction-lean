import HigherReconstruction.DiagonalSection31DROriginalOmegaOneEvolutionAt31
import HigherReconstruction.DiagonalSection31DROriginalHochEvenOmegaOneMixedMaps31
import HigherReconstruction.DiagonalSection31DROriginalHochEvenOmegaOneHorizontalAt31

/-! The target Ω₁ degree-one row: the actual even Hochschild quotient
differential from degree 0 to degree 1 remains, together with both
original signed binary terms on the same normalized quotient. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]



theorem nativeHochEvenOmegaOne_mixedRightAt31 (P : Palette k I) (W : ℕ)
    (z : DR.Hochschild.chain P .even (W:ℤ) 1 × DR.Hochschild.chain P .even (W:ℤ) 0)
    (m : ℕ) :
    let A := hochOps P W
    let X := A.omegaWireCoords31 z
    let V := Trunc P .even (W:ℤ) 1 m
    let U := Trunc P .even (W:ℤ) 0 m
    let R : V →ₗ[k] U →ₗ[k] V := IntervalQuotient.b P .even (W:ℤ) 1 0 m
    let y₁ := (A.D 0).omegaSignedOddAt31 z.2 m
    let x₀ := (Line.polyPiece31 k).lTensor V (z.1.val m)
    (A.term X 1 0).val m = HRForms.binary (A:=V) (B:=U) (C:=V) 1 (-1) 0 1 R x₀ y₁ := by
  intro A X V U R y₁ x₀
  have read : (A.term X 1 0).val m = HRForms.binary (A:=V) (B:=U) (C:=V) 1 (-1) 0 1
      ((normalizedPair (P:=P) W 0 (-1)).raw m) x₀ y₁ :=
    (A.omegaWireCoords_mixedAt31 z m).1
  exact read.trans (congrArg
    (fun Q : V →ₗ[k] U →ₗ[k] V => HRForms.binary (A:=V) (B:=U) (C:=V) 1 (-1) 0 1 Q x₀ y₁)
    (nativeHochEvenOmegaOne_muR31 P W m))

theorem nativeHochEvenOmegaOne_mixedLeftAt31 (P : Palette k I) (W : ℕ)
    (z : DR.Hochschild.chain P .even (W:ℤ) 1 × DR.Hochschild.chain P .even (W:ℤ) 0)
    (m : ℕ) :
    let A := hochOps P W
    let X := A.omegaWireCoords31 z
    let V := Trunc P .even (W:ℤ) 1 m
    let U := Trunc P .even (W:ℤ) 0 m
    let L : U →ₗ[k] V →ₗ[k] V := Weight.χ k (-1:ℤ) • IntervalQuotient.b P .even (W:ℤ) 0 1 m
    let y₁ := (A.D 0).omegaSignedOddAt31 z.2 m
    let x₀ := (Line.polyPiece31 k).lTensor V (z.1.val m)
    (A.term X 1 1).val m = HRForms.binary (A:=U) (B:=V) (C:=V) 1 0 1 0 L y₁ x₀ := by
  intro A X V U L y₁ x₀
  have read : (A.term X 1 1).val m = HRForms.binary (A:=U) (B:=V) (C:=V) 1 0 1 0
      ((normalizedPair (P:=P) W (-1) 0).raw m) y₁ x₀ :=
    (A.omegaWireCoords_mixedAt31 z m).2
  exact read.trans (congrArg
    (fun Q : U →ₗ[k] V →ₗ[k] V => HRForms.binary (A:=U) (B:=V) (C:=V) 1 0 1 0 Q y₁ x₀)
    (nativeHochEvenOmegaOne_muL31 P W m))

#print axioms nativeHochEvenOmegaOne_mixedRightAt31
#print axioms nativeHochEvenOmegaOne_mixedLeftAt31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
