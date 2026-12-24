import HigherReconstruction.PaperJoins.Sec031ActualOmegaOneAmbientUnaryJointProj
import HigherReconstruction.HRFormsHorizons
import HigherReconstruction.HRFormsCutOps

/-! Evaluate the actual Ops.curv, not a separately defined differential,
in the only two nonzero form degrees at the genuine one-simplex. -/
noncomputable section
namespace HigherReconstruction.HRForms
open scoped TensorProduct
open HigherReconstruction.OddRoof.DiscChart.Weight
open Finset
variable {k : Type} [Field k] [CharZero k]

namespace Ops
variable (A : Ops k) (z : A.Zero 1) (m : ℕ)

omit [CharZero k] in
/-- True cut of the horizontal 0-form curvature. -/
theorem intervalCurvatureZeroAt31 :
    (A.curv z 0).val m =
      (show A.OL m 1 0 from
        (A.δ 0 m).rTensor (Forms k 1) (intervalEmbedPiece31 k 0 ((z 0).val m))) +
        (2:k)⁻¹ • (show A.OL m 1 0 from
          binary 1 0 0 0 (A.B 0 0 m) ((z 0).val m) ((z 0).val m)) := by
  have h := Ops.curv_cut A z m 0
  rw [←h]
  simp only [linearCut,LinearMap.add_apply,quadraticCut,LinearMap.sum_apply,
    horizontalCut_at,verticalCut_at,pairCut_at]
  have hs : (∑ i : Fin (0+1), (A.term z 0 i).val m) = (A.term z 0 0).val m :=
    Fin.sum_univ_one _
  rw [hs]
  change (show A.OL m 1 0 from
      (A.δ 0 m).rTensor (Forms k 1) (intervalEmbedPiece31 k 0 ((z 0).val m))) +
      0 + (2:k)⁻¹ • (show A.OL m 1 0 from
        binary 1 0 0 0 (A.B 0 0 m) ((z 0).val m) ((z 0).val m)) = _
  rw [add_zero]

omit [CharZero k] in
/-- The actual degree-one curvature row contains the positive derivative
of the 0-form part, with both genuine signed mixed entries. No hand-coded
reversal of the underlying polynomial interval convention is made here. -/
theorem intervalCurvatureOneAt31 :
    (A.curv z 1).val m =
      (show A.OL m 1 1 from
        (A.δ (-1) m).rTensor (Forms k 1) (intervalEmbedPiece31 k 1 ((z 1).val m))) +
        (show A.OL m 1 1 from
          (d k 1).lTensor ((A.D 1).G m) (intervalEmbedPiece31 k 0 ((z 0).val m))) +
        (2:k)⁻¹ •
          ((show A.OL m 1 1 from binary 1 (-1) 0 1 (A.B 0 (-1) m) ((z 0).val m) ((z 1).val m)) +
            (show A.OL m 1 1 from binary 1 0 1 0 (A.B (-1) 0 m) ((z 1).val m) ((z 0).val m))) := by
  have h := Ops.curv_cut A z m 1
  rw [←h]
  simp only [linearCut,LinearMap.add_apply,quadraticCut,LinearMap.sum_apply,
    horizontalCut_at,verticalCut_at,pairCut_at]
  have hs : (∑ i : Fin (1+1), (A.term z 1 i).val m) =
      (A.term z 1 0).val m + (A.term z 1 1).val m :=
    Fin.sum_univ_two _
  rw [hs]
  change (show A.OL m 1 1 from
      (A.δ (-1) m).rTensor (Forms k 1) (intervalEmbedPiece31 k 1 ((z 1).val m))) +
      (show A.OL m 1 1 from
        (χ k 0 • (d k 1).lTensor ((A.D 1).G m)) (intervalEmbedPiece31 k 0 ((z 0).val m))) +
      (2:k)⁻¹ • ((show A.OL m 1 1 from binary 1 (-1) 0 1 (A.B 0 (-1) m) ((z 0).val m) ((z 1).val m)) +
        (show A.OL m 1 1 from binary 1 0 1 0 (A.B (-1) 0 m) ((z 1).val m) ((z 0).val m))) = _
  rw [show χ k 0 = (1:k) by simp [χ],one_smul]

/-- Reduction to these two exact complete rows is valid because the
published barycentric form algebra itself has no degrees >1. -/
theorem intervalCompleteMCByTwoCuts31 :
    A.MC z ↔ ∀ m : ℕ, (A.curv z 0).val m = 0 ∧ (A.curv z 1).val m = 0 := by
  constructor
  · intro h m
    exact ⟨congrArg (fun x : A.One 1 0 => x.val m) (h 0),
      congrArg (fun x : A.One 1 1 => x.val m) (h 1)⟩
  · intro h
    apply (A.finite_iff z).mpr
    intro f
    fin_cases f
    · exact Subtype.ext (funext (fun m => (h m).1))
    · exact Subtype.ext (funext (fun m => (h m).2))

#print axioms intervalCurvatureZeroAt31
#print axioms intervalCurvatureOneAt31
#print axioms intervalCompleteMCByTwoCuts31
end Ops
end HigherReconstruction.HRForms
end
