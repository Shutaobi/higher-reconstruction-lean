import HigherReconstruction.PeifferLiteralTaylorTripleExpansion31
import HigherReconstruction.PeifferLiteralTaylorTripleDesuspension31

/-! Read the phase on three arbitrary supported inputs of the same
unbounded algebraic bar model. Each vector's own finite support is used. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open BarTriangular BarVariation
variable {k J Q : Type*} [Field k] [AddCommGroup Q] [Module k Q]

theorem literal_desuspension_word_even31
    (g : J → ℤ) (m : List J → Letters k J) (F : Words k J →ₗ[k] Q)
    (x y z : Letters k J) (hx : ∀ a ∈ x.support, g a = -1)
    (hy : ∀ b ∈ y.support, g b = -1) :
    F (letter (taylor (BarDesuspension.twist g m) (letter x * letter y * letter z))) =
      -F (letter (taylor m (letter x * letter y * letter z))) := by
  let S : Words k J →ₗ[k] Q := F.comp (letter.comp (taylor (BarDesuspension.twist g m)))
  let T : Words k J →ₗ[k] Q := F.comp (letter.comp (taylor m))
  change S (letter x * letter y * letter z) = -(T (letter x * letter y * letter z))
  rw [literal_word_triple_read_sum31 S, literal_word_triple_read_sum31 T]
  calc
    _ = x.sum (fun a r => r • y.sum (fun b s =>
        s • z.sum (fun c t => t • (-T (word [a,b,c]))))) := by
      apply Finsupp.sum_congr
      intro a ha
      apply congrArg (x a • ·)
      apply Finsupp.sum_congr
      intro b hb
      apply congrArg (y b • ·)
      apply Finsupp.sum_congr
      intro c _
      apply congrArg (z c • ·)
      simpa only [S, T, LinearMap.comp_apply, taylor_word] using
        literal_desuspension_even_triple31 g m F a b c (hx a ha) (hy b hb)
    _ = _ := by
      simp only [Finsupp.sum, smul_neg, Finset.sum_neg_distrib]

#print axioms literal_desuspension_word_even31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
end
