import HigherReconstruction.PeifferOrdinaryZero
import HigherReconstruction.PeifferFiniteOmega

/-! # The literal good first section maps strictly to the ordinary algebra
This is the unique quotient factor of the augmentation on τ≤0, and
its map on H⁰ is checked using the prescribed balanced-word labels.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap HHBarMap.DGSide COS
open PeifferLinear PeifferBridge TwoTerm
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ)

open ResidueDual
open NCCR
variable {R : Type u} [Ring R] [Algebra (O k) R] [Algebra k R] [IsScalarTower k (O k) R]
  {F : Parameter k W.words.fragment.H0 R} {C : ResidueDual.Chart k R}
  {s : (balanced W).Choice} (p : ResidueDual.Chart.Duality F C (Kernel.actions s))

include p in
theorem ker_zero [Module.Finite k W.words.fragment.H0] :
    Subsingleton (LinearMap.ker (balanced W).bd) :=
  by
    letI := F.omega_zero
    exact p.omega.injective.subsingleton

include p in
theorem window_minus_zero [Module.Finite k W.words.fragment.H0] :
    Subsingleton (H (window W) (-1)) := by
  letI := ker_zero W p
  exact (windowHminus W).symm.injective.subsingleton

private theorem projectLabel {A : Type u} [Ring A] [Algebra k A]
    {X : AlgebraDG k} (a : Augmentation X A)
    (v : H X 0 ≃ₗ[k] A) (w : H (X.window (-1)) 0 ≃ₗ[k] A)
    (start : ∀ x, v ((At.boundaries X.W X.d 0).mkQ x) = a.π x.val)
    (finish : ∀ x, w (X.windowEquiv (by decide : (-1:ℤ) ≤ 0) le_rfl x) = v x) :
    ∃ f : StrictDG (X.window (-1)).W (X.window (-1)).d (ordinary k A).W (ordinary k A).d,
      ∀ x, label0 k A (f.onH 0 x) = w x := by
  obtain ⟨f,hf⟩ := strictProjection a (by decide : (-1:ℤ) ≤ 0)
  refine ⟨f, fun x => ?_⟩
  obtain ⟨z,rfl⟩ := (X.windowEquiv (by decide : (-1:ℤ) ≤ 0) le_rfl).surjective x
  rw [hf,finish]
  obtain ⟨u,rfl⟩ := (At.boundaries X.W X.d 0).mkQ_surjective z
  exact (label_mk a u).trans (start u).symm

set_option maxHeartbeats 500000 in
theorem proj_exists :
    ∃ f : StrictDG (window W).W (window W).d (ordinary k W.words.fragment.H0).W
      (ordinary k W.words.fragment.H0).d,
      ∀ x, label0 k W.words.fragment.H0 (f.onH 0 x) = windowH0 W x :=
  projectLabel (Adjoined.augmentation W) (fullH0 W) (windowH0 W) (fullH0_mk W) (fullH0_natural W)

include p in
theorem isolated_projection [Module.Finite k W.words.fragment.H0] :
    ∃ f : Edge (window W) (ordinary k W.words.fragment.H0),
      ∀ x, label0 k W.words.fragment.H0 (f.equiv 0 x) = windowH0 W x := by
  obtain ⟨f,hf⟩ := proj_exists W
  have hf' : f.QuasiIso := by
    intro i
    by_cases e : i = 0
    · subst i
      have eq : ⇑(f.onH 0) = (label0 k W.words.fragment.H0).symm ∘ windowH0 W :=
        funext fun x => ((label0 k W.words.fragment.H0).symm_apply_apply _).symm.trans
          (congrArg (label0 k W.words.fragment.H0).symm (hf x))
      rw [eq]
      exact (label0 k W.words.fragment.H0).symm.bijective.comp (windowH0 W).bijective
    have source : Subsingleton (H (window W) i) := by
      rcases lt_trichotomy i (-1) with h|h|h
      · exact (window W).H_zero_of_weight ((full W).window_below (-1) i h)
      · subst i
        exact window_minus_zero W p
      · exact (window W).H_zero_of_weight ((full W).window_above (-1) i (by omega))
    exact bijective_subsingleton _ source
      ((ordinary k W.words.fragment.H0).H_zero_of_weight (only_zero _ _ i e))
  exact ⟨⟨f,hf'⟩,hf⟩

#print axioms window_minus_zero
#print axioms isolated_projection
end HigherReconstruction.PeifferBar.Adjoined

