import HigherReconstruction.PeifferPresentation

/-! # Ordinary-algebra Ext via the same normalized bar implementation

This specializes the verified dg construction to degree zero. No external
unconstrained vector-space family represents Ext over Λ. In particular
the BCL restriction and the IW duality inputs have independent endpoints.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR
open HHPrimitive COS HHBarMap
universe u


variable (k Λ : Type u) [Field k] [Ring Λ] [Algebra k Λ]

def weight (n : ℤ) : Submodule k Λ := if n = 0 then ⊤ else ⊥

theorem internal : DirectSum.IsInternal (weight k Λ) := by
  apply internal_of_weight_projection (weight k Λ) (fun i => if i = 0 then LinearMap.id else 0)
  · apply top_unique
    exact le_iSup_of_le 0 (by simp [weight])
  · intro i x hx
    by_cases hi : i = 0
    · rw [if_pos hi]; rfl
    · rw [weight,if_neg hi,Submodule.mem_bot] at hx
      rw [hx,map_zero]
  · intro i j ne x hx
    by_cases hi : i = 0
    · subst i
      rw [weight,if_neg ne,Submodule.mem_bot] at hx
      rw [hx,map_zero]
    · rw [if_neg hi]; rfl

def ordinary : AlgebraDG k where
  T := Λ
  W := weight k Λ
  d := 0
  valid := {
    grading := internal k Λ
    unit := by simp [weight]
    product := by
      intro i j x y hx hy
      by_cases hi : i=0
      · by_cases hj : j=0
        · simp [weight,hi,hj]
        · rw [weight,if_neg hj,Submodule.mem_bot] at hy
          rw [hy,mul_zero]; exact Submodule.zero_mem _
      · rw [weight,if_neg hi,Submodule.mem_bot] at hx
        rw [hx,zero_mul]; exact Submodule.zero_mem _
    shift := by intro i x _; exact Submodule.zero_mem _
    square := fun _ => rfl
    leibniz := by intros; simp }

def augmentation : Augmentation (ordinary k Λ) Λ where
  nonpos := by
    intro i hi
    exact if_neg (ne_of_gt hi)
  π := AlgHom.id k Λ
  lower := by
    intro i hi x hx
    change x ∈ weight k Λ i at hx
    rw [weight,if_neg hi,Submodule.mem_bot] at hx
    exact hx
  d := fun _ => rfl

variable [Nontrivial Λ]

def basis : HomBasis (ordinary k Λ) :=
  letI : Nontrivial (ordinary k Λ).T := (inferInstance : Nontrivial Λ)
  HomBasis.choose _

abbrev algebra := (basis k Λ).presentation (augmentation k Λ)

abbrev Ext (X Y : Type u) [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X]
    [IsScalarTower k Λᵐᵒᵖ X] [AddCommGroup Y] [Module k Y]
    [Module Λᵐᵒᵖ Y] [IsScalarTower k Λᵐᵒᵖ Y] (i : ℤ) :=
  Intrinsic.Ext (algebra k Λ) X Y i

#print axioms ordinary
#print axioms Ext
end HigherReconstruction.PeifferBar.NCCR

