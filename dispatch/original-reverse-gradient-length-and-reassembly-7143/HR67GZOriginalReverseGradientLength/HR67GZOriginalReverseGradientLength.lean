import HigherReconstruction.HR67VdBCircularDerivativeCoefficients
import HigherReconstruction.HR67GZOriginalGeneratorLengthFloor

/-! At fixed actual path length n, the original reverse gradient reads
only the finite cyclic derivative of W(n+1). This does not say that the
reverse generator has output in just one length. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords
open CompletedQuotient CompletedGinzburg Literal Moser
open scoped Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

def originalReverseGradientAtLength (W : Series k J) (a : J) (n : ℕ)
    (p : {p : (PCDual.GZ.gamma q).Path // p.arrows.length = n}) : k :=
  if p.val.start = q.dst a then
    read original (fun w => vdbCyclicDerivativeCoeff a (W (n + 1)) w) p.val.arrows
  else 0

theorem originalReverseGradientAtLength_eq (W : Series k J) (a : J) (n : ℕ)
    (p : {p : (PCDual.GZ.gamma q).Path // p.arrows.length = n}) :
    originalReverseGradientAtLength q W a n p = gradient q W a p.val := by
  by_cases hs : p.val.start = q.dst a
  · by_cases h : ∃ w : List J, w.map (original (I:=I) (J:=J)) = p.val.arrows
    · obtain ⟨w, hw⟩ := h
      have hi : Function.Injective (original (I:=I) (J:=J)) :=
        fun _ _ e => Sum.inl.inj (Sum.inl.inj e)
      have hl := congrArg List.length hw
      rw [List.length_map] at hl
      have hn : w.length = n := hl.trans p.property
      calc
        _ = vdbCyclicDerivativeCoeff a (W (n + 1)) w := by
          unfold originalReverseGradientAtLength
          rw [if_pos hs, ← hw, read_map hi]
        _ = deriv k a (W (n + 1)) w := (deriv_coeff_vdbCyclicDerivative a (W (n + 1)) w).symm
        _ = deriv k a (W (w.length + 1)) w :=
          congrArg (fun m : ℕ => deriv k a (W (m + 1)) w) hn.symm
        _ = _ := (gradient_letter q W a p.val hs w hw.symm).symm
    · rw [originalReverseGradientAtLength, gradient, if_pos hs, if_pos hs]
      exact (read_out _ _ _ h).trans (read_out _ _ _ h).symm
  · rw [originalReverseGradientAtLength, gradient, if_neg hs, if_neg hs]

theorem originalReverseGradientAtLength_below_two {W : Series k J} (hW : Normal q W)
    (a : J) (n : ℕ) (p : {p : (PCDual.GZ.gamma q).Path // p.arrows.length = n})
    (hn : n < 2) : originalReverseGradientAtLength q W a n p = 0 := by
  rw [originalReverseGradientAtLength_eq]
  exact originalGradient_zero_below_two hW a p.val (p.property.symm ▸ hn)

#print axioms originalReverseGradientAtLength_eq
#print axioms originalReverseGradientAtLength_below_two
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
