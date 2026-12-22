import HigherReconstruction.PeifferMarkedFullOddClassRead31
import HigherReconstruction.PeifferMarkedFullSameChoiceCubicProject31

/-! The class of the actual signed cubic equals the same already normalized
crossed-extension representative read through the genuine odd kernel lift.
No comparison of different auxiliary F₂'s is made. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) (c : (balanced W).Choice)

def markedFullSameChoiceMinusGamma31 (a b t : W.words.fragment.H0) :
    LinearMap.ker (balanced W).bd := by
  let q := (balanced W).representative c c
  have h : (balanced W).bd (q.val a b t) = 0 := q.property.1 a b t
  exact -(⟨q.val a b t, LinearMap.mem_ker.mpr h⟩ :
    LinearMap.ker (balanced W).bd)

theorem markedFullSameChoiceMinusGamma_val31 (a b t : W.words.fragment.H0) :
    (markedFullSameChoiceMinusGamma31 W c a b t).val =
      -HigherReconstruction.gamma (balanced W).act c.σ (fun x y => c.v x y) a b t := by
  change -((balanced W).bar2 c c.v a b t) =
    -HigherReconstruction.gamma (balanced W).act c.σ (fun x y => c.v x y) a b t
  exact congrArg (fun z : W.words.fragment.D => -z)
    ((balanced W).bar2_apply c c.v a b t)

theorem markedFullSameChoiceCubic_class31 (a b t : W.words.fragment.H0) :
    markedFullCycleClass31 W (-1) (markedFullSameChoiceCubicCycle31 W c a b t) =
      markedFullCycleClass31 W (-1)
        (markedFullOddKernelCycle31 W (markedFullSameChoiceMinusGamma31 W c a b t)) := by
  apply (markedFullOddClass_eq_iff_projection31 W _ _).mpr
  have h := markedFullSameChoiceCubic_project31 W c a b t
  have h' := (markedFullOddKernelCycle_project31 W
    (markedFullSameChoiceMinusGamma31 W c a b t)).trans
      (markedFullSameChoiceMinusGamma_val31 W c a b t)
  exact h.trans h'.symm

#print axioms markedFullSameChoiceMinusGamma31
#print axioms markedFullSameChoiceMinusGamma_val31
#print axioms markedFullSameChoiceCubic_class31
end HigherReconstruction.PeifferBar.Adjoined
