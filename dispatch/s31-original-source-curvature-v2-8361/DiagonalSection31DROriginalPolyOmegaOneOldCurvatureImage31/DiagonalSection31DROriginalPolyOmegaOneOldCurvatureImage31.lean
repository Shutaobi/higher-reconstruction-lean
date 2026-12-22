import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneEvenBinaryAt31
import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneEvenResidualCut31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneCutEven31

/-! Inserting the ordinary source Schouten half-bracket into Ω₁
exterior grade zero gives the very same native curvature cut. This is
a typed equality of output coefficients, not a re-elaboration of an
iff connecting the whole completed MC subtype to the old equations. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativePolyOmegaOne_oldCurvatureImage31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ) :
    let A := polyOps k o W
    let X : A.Zero 1 := A.omegaWireCoords31 z
    let V := Weight.Trunc k I W 1 m
    let E := Weight.Trunc k I W 2 m
    let R : V →ₗ[k] V →ₗ[k] E := DR.Vectors.op o k W 1 1 m
    let x : V ⊗[k] Polynomial k := z.1.val m
    let B : E ⊗[k] Polynomial k := HigherReconstruction.OddRoof.CompletedInterval.bracket
      (k:=k) (V:=V) (U:=V) (W:=E) R x x
    (A.curv X 0).val m =
      (Line.poly31 k).toLinearMap.lTensor E ((2:k)⁻¹ • B) := by
  intro A X V E R x B
  let M : (E ⊗[k] Polynomial k) →ₗ[k] (E ⊗[k] Forms k 1) :=
    (Line.poly31 k).toLinearMap.lTensor E
  let b : E ⊗[k] Forms k 1 := (A.term X 0 0).val m
  let C : E ⊗[k] Forms k 1 := (A.curv X 0).val m
  have hC : C = (2:k)⁻¹ • b := nativePolyOmegaOne_evenResidualCut31 o W z m
  have hB : b = M B := by
    let x₀ : V ⊗[k] ↥(piece k 1 0) := (Line.polyPiece31 k).lTensor V x
    let q : E ⊗[k] Forms k 1 := HRForms.binary (A:=V) (B:=V) (C:=E) 1 0 0 0 R x₀ x₀
    have h₁ : b = q := nativePolyOmegaOne_evenBinaryAt31 o W z m
    have h₂ := Line.cut_even_binary31 (k:=k) (V:=V) (W:=E) R x x
    dsimp only [q, x₀] at h₁
    dsimp only [M, B]
    exact h₁.trans h₂
  change C = M ((2:k)⁻¹ • B)
  exact hC.trans ((congrArg (fun t : E ⊗[k] Forms k 1 => (2:k)⁻¹ • t) hB).trans
    (map_smul M (2:k)⁻¹ B).symm)

#print axioms nativePolyOmegaOne_oldCurvatureImage31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
