import HigherReconstruction.IQZero
import HigherReconstruction.PeifferOrdinaryZero

/-!
# Acyclic h-adjoined quotients admit an actual two-arrow span and an induced window span
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic
open D5Contact.Formal.Geometry IsLocalRing
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000

open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open ResidueDual ResidueDual.Series
attribute [local instance] Series.isLocal Series.isNoetherian
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) (P : Pack k W.words.fragment.H0)



open NCCR

variable [Subsingleton W.words.fragment.H0]

def collapse {A : Type u} [Ring A] [Algebra k A] [Subsingleton A]
    (e : W.words.fragment.H0 ≃ₐ[k] A) : Edge (full W) (ordinary k A) := by
  let p : COS.Augmentation (full W) A :=
    { nonpos := full_nonpositive W
      π := e.toAlgHom.comp (aug W)
      lower := by intro _ _ _ _; exact Subsingleton.elim _ _
      d := fun _ => Subsingleton.elim _ _ }
  refine ⟨strictAug p,fun i => bijective_subsingleton _ (silent W i) ?_⟩
  by_cases hi : i = 0
  · subst i
    exact (label0 k A).injective.subsingleton
  · exact (ordinary k A).H_zero_of_weight (only_zero k A i hi)

variable {Γ : Type u} [Ring Γ] [Algebra k Γ] (Z : HAdjoin.Data k Γ)
    (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)

theorem acyclic_span : fullOver W Z φ ∧ windowOver W Z φ := by
  letI : Subsingleton Z.words.fragment.H0 := φ.symm.injective.subsingleton
  let v := ((Zigzag.nil (full W)).fwd (collapse W φ)).bwd (collapse Z AlgEquiv.refl)
  exact ⟨⟨v,fun _ => Subsingleton.elim _ _⟩,⟨v.window (-1),fun _ => Subsingleton.elim _ _⟩⟩

#print axioms collapse
#print axioms acyclic_span

end HigherReconstruction.PeifferBar.Adjoined.Modifying

