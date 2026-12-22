import HigherReconstruction.PeifferMarkedFullChoiceOddActions31
import HigherReconstruction.PeifferMarkedFullSameChoiceCubic31

/-! The actual full-quotient cubic reads the same signed Peiffer representative
on three degree-zero inputs. This is not an identification of arbitrary F₂ lifts. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
universe u

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) (c : (balanced W).Choice)

theorem markedFullSameChoiceCubic_project31 (a b t : W.words.fragment.H0) :
    W.words.fragment.π (W.out1 (markedFullSameChoiceCubicRaw31 W c a b t)) =
      -HigherReconstruction.gamma (balanced W).act c.σ (fun x y => c.v x y) a b t := by
  let p : W.Q →ₗ[k] W.words.fragment.D := W.words.fragment.π.comp W.out1
  have hL :
      p (markedFullChoiceSigma31 W c a * markedFullChoiceMinusVVal31 W c b t) =
        -((balanced W).act.L (c.σ a) (c.v b t)) := by
    exact (markedFullChoiceOddWordLift_left_project31 W (c.σ a) (-(c.v b t))).trans
      (map_neg ((balanced W).act.L (c.σ a)) (c.v b t))
  have hR :
      p (markedFullChoiceMinusVVal31 W c a b * markedFullChoiceSigma31 W c t) =
        -((balanced W).act.R (c.σ t) (c.v a b)) := by
    exact (markedFullChoiceOddWordLift_right_project31 W (c.σ t) (-(c.v a b))).trans
      (map_neg ((balanced W).act.R (c.σ t)) (c.v a b))
  have hV (x y : W.words.fragment.H0) :
      p (markedFullChoiceMinusVVal31 W c x y) = -(c.v x y) :=
    markedFullChoiceMinusV_project31 W c x y
  change p (markedFullSameChoiceCubicRaw31 W c a b t) =
    -HigherReconstruction.gamma (balanced W).act c.σ (fun x y => c.v x y) a b t
  simp only [markedFullSameChoiceCubicRaw31, map_sub, map_add, hL, hR, hV,
    HigherReconstruction.gamma]
  abel

#print axioms markedFullSameChoiceCubic_project31
end HigherReconstruction.PeifferBar.Adjoined
