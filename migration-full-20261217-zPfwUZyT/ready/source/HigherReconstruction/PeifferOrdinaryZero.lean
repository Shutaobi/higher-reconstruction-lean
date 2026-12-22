import HigherReconstruction.PeifferOrdinaryExt

/-! # The canonical H⁰ labels of the ordinary target and of the projection -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR
open HHPrimitive COS HHBarMap
universe u

open HHBarMap.DGSide
variable (k R : Type u) [Field k] [Ring R] [Algebra k R]

theorem only_zero (i : ℤ) (h : i ≠ 0) : (ordinary k R).W i = ⊥ :=
  if_neg h

def val0 : H (ordinary k R) 0 →ₗ[k] R :=
  (At.boundaries (ordinary k R).W (ordinary k R).d 0).liftQ
    (At.cycles (ordinary k R).W (ordinary k R).d 0).subtype (by
      rintro x ⟨y,_,hy⟩
      exact hy.symm)

def label0 : H (ordinary k R) 0 ≃ₗ[k] R := by
  apply LinearEquiv.ofBijective (val0 k R)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨u,rfl⟩ := (At.boundaries (ordinary k R).W (ordinary k R).d 0).mkQ_surjective x
    have hu : u = 0 := Subtype.ext hx
    rw [hu,map_zero]
  · intro r
    let z : At.cycles (ordinary k R).W (ordinary k R).d 0 := ⟨r, by
      constructor
      · change r ∈ weight k R 0
        simp [weight]
      · rfl⟩
    exact ⟨(At.boundaries (ordinary k R).W (ordinary k R).d 0).mkQ z,rfl⟩

variable {k R}

def strictAug {X : AlgebraDG k} (a : Augmentation X R) :
    StrictDG X.W X.d (ordinary k R).W (ordinary k R).d where
  alg := a.π
  grade := by
    intro i x hx
    by_cases h : i = 0
    · subst i
      change a.π x ∈ weight k R 0
      simp [weight]
    · rw [only_zero k R i h,Submodule.mem_bot]
      exact a.lower h hx
  chain x := a.d x

theorem label_mk {X : AlgebraDG k} (a : Augmentation X R) (x : At.cycles X.W X.d 0) :
    label0 k R ((strictAug a).onH 0 ((At.boundaries X.W X.d 0).mkQ x)) = a.π x.val := rfl

theorem strictProjection {X : AlgebraDG k} (a : Augmentation X R) {c : ℤ} (hc : c ≤ 0) :
    ∃ f : StrictDG (X.window c).W (X.window c).d (ordinary k R).W (ordinary k R).d,
      ∀ x, f.onH 0 (X.windowEquiv hc le_rfl x) = (strictAug a).onH 0 x := by
  let g := X.incl.thenMap (strictAug a)
  have lo : ∀ i, i < c → (ordinary k R).W i = ⊥ :=
    fun i hi => only_zero k R i (by omega)
  refine ⟨X.neg.factor c g lo,fun x => ?_⟩
  have e : X.incl.onH 0 ((X.inclEquiv 0 le_rfl).symm x) = x :=
    (X.inclEquiv 0 le_rfl).apply_symm_apply x
  exact (X.neg.factor_H c g lo 0 _).trans
    ((StrictDG.thenMap_H X.incl (strictAug a) 0 _).trans (congrArg ((strictAug a).onH 0) e))

#print axioms label0
#print axioms strictProjection
end HigherReconstruction.PeifferBar.NCCR

