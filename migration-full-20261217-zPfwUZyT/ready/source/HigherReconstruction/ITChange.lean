import HigherReconstruction.IQDual

/-!
# Classification of the actual degree −1 maps over an arbitrary ordinary-algebra isomorphism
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

  (f : COS.H (full W) (-1) ≃ₗ[k] COS.H (full Z) (-1))

def compatible : Prop :=
  (∀ a x, f (multiply ((fullH0 W).symm a) x rfl) =
    multiply ((fullH0 Z).symm (φ a)) (f x) rfl) ∧
  (∀ x a, f (multiply x ((fullH0 W).symm a) rfl) =
    multiply (f x) ((fullH0 Z).symm (φ a)) rfl)

def moved (Q : Pack k Z.words.fragment.H0) (hf : compatible φ f) : Represents Z Q where
  e := (f.symm.trans p.e).trans (P.chart.intrinsic Q.chart φ).dual
  left := by
    intro b y
    obtain ⟨a,rfl⟩ := φ.surjective b
    obtain ⟨x,rfl⟩ := f.surjective y
    rw [← hf.1]
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,p.left]
    exact (P.chart.intrinsic Q.chart φ).change.coeff.left _ _
  right := by
    intro y b
    obtain ⟨a,rfl⟩ := φ.surjective b
    obtain ⟨x,rfl⟩ := f.surjective y
    rw [← hf.2]
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,p.right]
    exact (P.chart.intrinsic Q.chart φ).change.coeff.right _ _

theorem moved_apply (hf : compatible φ f) (x : COS.H (full W) (-1)) :
    (p.moved φ f Q hf).e (f x) = (P.chart.intrinsic Q.chart φ).dual (p.e x) := by
  change (P.chart.intrinsic Q.chart φ).dual (p.e (f.symm (f x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem classification : compatible φ f ↔
    ∃! u : (Subring.center Q.R)ˣ, ∀ x, q.e (f x) =
      (u : Subring.center Q.R) • (P.chart.intrinsic Q.chart φ).dual (p.e x) := by
  constructor
  · intro hf
    obtain ⟨u,h,uniq⟩ := (p.moved φ f Q hf).unit q
    refine ⟨u,fun x => ?_,fun v hv => uniq v ?_⟩
    · rw [h,p.moved_apply]
    · intro y
      obtain ⟨x,rfl⟩ := f.surjective y
      rw [hv,p.moved_apply]
  · rintro ⟨u,h,_⟩
    let g := (P.chart.intrinsic Q.chart φ).change.scaled u
    constructor
    · intro a x
      apply q.e.injective
      rw [q.left,h,h,p.left]
      exact g.left _ _
    · intro x a
      apply q.e.injective
      rw [q.right,h,h,p.right]
      exact g.right _ _

#print axioms moved
#print axioms moved_apply
#print axioms classification
end Represents

end HigherReconstruction.PeifferBar.Adjoined.Modifying

