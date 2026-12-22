import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneOldCurvatureCutIff31
import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneSlopeCertified31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneHighCurvature31

/-! The native source Ω₁ Maurer–Cartan condition is precisely the two original completed polynomial rows at every cut. Higher exterior rows vanish on this same carrier. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativePolyOmegaOne_mc_iff_oldRows31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) :
    let A := polyOps k o W
    let X : A.Zero 1 := A.omegaWireCoords31 z
    A.MC X ↔ ∀ m, nativePolyOmegaOne_oldCurvatureRow31 o W z m ∧
      nativePolyOmegaOne_oldEvolutionRow31 o W z m := by
  intro A X
  rw [A.omegaOne_mc_iff_rows31]
  constructor
  · intro h m
    have h₀ : (A.curv X 0).val m = 0 :=
      congrArg (fun t : A.One 1 0 => t.val m) h.1
    have h₁ : (A.curv X 1).val m = 0 :=
      congrArg (fun t : A.One 1 1 => t.val m) h.2
    exact ⟨(nativePolyOmegaOne_oldCurvatureRow_iff31 o W z m).mp h₀,
      (nativePolyOmegaOne_oldEvolutionRow_iff31 o W z m).mp h₁⟩
  · intro h
    constructor
    · apply Subtype.ext
      funext m
      exact (nativePolyOmegaOne_oldCurvatureRow_iff31 o W z m).mpr (h m).1
    · apply Subtype.ext
      funext m
      exact (nativePolyOmegaOne_oldEvolutionRow_iff31 o W z m).mpr (h m).2

#print axioms nativePolyOmegaOne_mc_iff_oldRows31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
