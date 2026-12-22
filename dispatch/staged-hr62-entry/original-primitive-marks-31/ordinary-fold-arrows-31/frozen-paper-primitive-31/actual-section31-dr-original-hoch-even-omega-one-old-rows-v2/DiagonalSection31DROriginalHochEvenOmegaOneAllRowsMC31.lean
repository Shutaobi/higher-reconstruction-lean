import HigherReconstruction.DiagonalSection31DROriginalHochEvenOmegaOneOldRows31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneHighCurvature31

/-! Detect the native Ω₁ MC condition by the two already recognized
old rows at every cut; the existing theorem kills all higher form rows. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativeHochEvenOmegaOne_mc_iff_oldRows31 (P : Palette k I) (W : ℕ)
    (z : NativeHochEvenOmegaOneWires31 P W) :
    let A := hochOps P W
    let X : A.Zero 1 := A.omegaWireCoords31 z
    A.MC X ↔ ∀ m, nativeHochEvenOmegaOne_curvatureRow31 P W z m ∧
      nativeHochEvenOmegaOne_evolutionRow31 P W z m := by
  intro A X
  rw [A.omegaOne_mc_iff_rows31]
  constructor
  · intro h m
    have h₀ : (A.curv X 0).val m = 0 := congrArg (fun t : A.One 1 0 => t.val m) h.1
    have h₁ : (A.curv X 1).val m = 0 := congrArg (fun t : A.One 1 1 => t.val m) h.2
    exact ⟨(nativeHochEvenOmegaOne_curvatureCuts_iff31 P W z m).mp h₀,
      (nativeHochEvenOmegaOne_slopeCuts_iff31 P W z m).mp h₁⟩
  · intro h
    constructor
    · apply Subtype.ext
      funext m
      exact (nativeHochEvenOmegaOne_curvatureCuts_iff31 P W z m).mpr (h m).1
    · apply Subtype.ext
      funext m
      exact (nativeHochEvenOmegaOne_slopeCuts_iff31 P W z m).mpr (h m).2

#print axioms nativeHochEvenOmegaOne_mc_iff_oldRows31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
