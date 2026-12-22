import HigherReconstruction.ITLine
import HigherReconstruction.PeifferOmegaCriterion

/-!
# The §5.2 cyclic-orbit lemma, now including zero and independence of every normalization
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



namespace Represents
variable {W P} (p : Represents W P)
  {Γ : Type u} [Ring Γ] [Algebra k Γ] {Z : HAdjoin.Data k Γ}
  {Q : Pack k Z.words.fragment.H0} (q : Represents Z Q)
  (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)

theorem first :
    windowOver W Z φ ↔ (P.chart.intrinsic Q.chart φ).change.transportEquiv '' p.line = q.line := by
  rcases subsingleton_or_nontrivial W.words.fragment.H0 with z | h
  · letI : Subsingleton Z.words.fragment.H0 := φ.symm.injective.subsingleton
    letI : Subsingleton Q.chart.actions.HH3 := (silent_class Z Q).1
    refine ⟨fun _ => ?_,fun _ => (acyclic_span W Z φ).2⟩
    rw [p.vanishes,q.vanishes,Set.image_singleton]
    exact congrArg (fun x => ({x} : Set Q.chart.actions.HH3)) (Subsingleton.elim _ _)
  · letI : Nontrivial Z.words.fragment.H0 := φ.injective.nontrivial
    let s := Classical.choice (balanced W).choices_exist
    let t := Classical.choice (balanced Z).choices_exist
    rw [p.nonzero_formula,q.nonzero_formula]
    exact first_omega W Z φ P.chart Q.chart (P.chart.intrinsic Q.chart φ)
      (p.coefficient s) (q.coefficient t) s t

theorem refl (W : HAdjoin.Data k Λ) : windowOver W W AlgEquiv.refl := by
  refine ⟨Zigzag.nil _,fun x => ?_⟩
  rw [Zigzag.equiv_nil]
  rfl

theorem independent (r : Represents W P) : p.line = r.line :=
  ((p.first p AlgEquiv.refl).mp (refl W)).symm.trans
    ((p.first r AlgEquiv.refl).mp (refl W))

theorem change_sections [Nontrivial W.words.fragment.H0]
    (r : Represents W P) (s t : (balanced W).Choice) :
    p.line = r.regularLine s t := by
  let a := Classical.choice (balanced W).choices_exist
  have e := (p.first p AlgEquiv.refl).mp (refl W)
  refine e.symm.trans ?_
  rw [p.nonzero_formula]
  exact (first_omega W W AlgEquiv.refl P.chart P.chart (P.chart.intrinsic P.chart AlgEquiv.refl)
      (p.coefficient a) (r.coefficient s) a t).mp (refl W)

theorem reparameterize (P' : Pack k W.words.fragment.H0) (r : Represents W P') :
    (P.chart.intrinsic P'.chart AlgEquiv.refl).change.transportEquiv '' p.line = r.line :=
  (p.first r AlgEquiv.refl).mp (refl W)

#print axioms reparameterize
#print axioms first
#print axioms independent
#print axioms change_sections
end Represents

end HigherReconstruction.PeifferBar.Adjoined.Modifying

