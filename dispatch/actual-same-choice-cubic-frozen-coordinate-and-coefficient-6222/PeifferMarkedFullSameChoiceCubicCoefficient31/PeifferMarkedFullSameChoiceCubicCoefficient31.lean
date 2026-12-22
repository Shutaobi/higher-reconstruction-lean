import HigherReconstruction.PeifferMarkedFullSameChoiceCubicHistorical31
import HigherReconstruction.PeifferTwoTerm

/-! Read the actual full quotient cubic in the existing normalized BKS
coefficient coordinate. The original Choice and its coefficient map
are unchanged. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
universe u

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) (c : (balanced W).Choice)
  {C M : Type*} [CommRing C] [AddCommGroup M] [Module k M] [Module C M]
  [SMulCommClass C k M]
  {a : FixedPhi.Actions k C W.words.fragment.H0 M}
  (p : PeifferBridge.Coefficients (balanced W) c a)

theorem markedFullSameChoiceCubic_minimal_read31 (x y z : W.words.fragment.H0) :
    p.e ((fullHminus W).symm
      (markedFullCycleClass31 W (-1) (markedFullSameChoiceCubicCycle31 W c x y z))) =
        (TwoTerm.minimal p c).val x y z := by
  let g : LinearMap.ker (balanced W).bd :=
    ⟨HigherReconstruction.gamma (balanced W).act c.σ (fun a b => c.v a b) x y z,
      ((balanced W).representative c c).property.1 x y z⟩
  have h : markedFullSameChoiceMinusGamma31 W c x y z = -g := by
    apply Subtype.ext
    exact markedFullSameChoiceMinusGamma_val31 W c x y z
  have hCycle : (p.cycle c).val x y z = p.e g := p.cycle_formula c x y z
  rw [markedFullSameChoiceCubic_fullHminus_symm31, h]
  change p.e (-g) = -((p.cycle c).val x y z)
  rw [map_neg, hCycle]

#print axioms markedFullSameChoiceCubic_minimal_read31
end HigherReconstruction.PeifferBar.Adjoined
