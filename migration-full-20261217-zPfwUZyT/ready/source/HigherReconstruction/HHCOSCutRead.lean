import HigherReconstruction.HHCOSEndpoint
import HigherReconstruction.HHCOSSpan
import HigherReconstruction.HHBarWindowAugment

/-!
# Reading the prescribed H⁰ map through the two truncations

The projection is the actual quotient algebra projection on cycles.
For c = -1, both H⁰ and H⁻¹ have the prescribed transport. We derive
the square in either direction rather than assume an arbitrary choice
of identification of the two cohomology groups.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open DGSide

universe u
variable {k S Q J R Q₁ J₁ : Type u} [Field k] [Ring S] [Algebra k S]
  [Ring Q] [Algebra k Q] [Ring R] [Algebra k R] [Ring Q₁] [Algebra k Q₁]
  {U : Model k J S} {U₁ : Model k J₁ R}
  {P₁ : DGSide U₁ Q₁} {P₂ : DGSide U Q}


variable (P : DGSide U Q) {c : ℤ} (h : c ≤ 0)

def projectTrunc (h : c ≤ 0) : H (truncated P c) 0 →ₗ[k] S :=
  (At.boundaries (P.truncW c) (P.truncD c) 0).liftQ
    ((P.truncπ h).toLinearMap.comp (At.cycles (P.truncW c) (P.truncD c) 0).subtype) (by
      rintro x ⟨y,_,e⟩
      exact (congrArg (P.truncπ h) e.symm).trans (P.truncπ_d h y))

theorem projectTrunc_mk (x : At.cycles (P.truncW c) (P.truncD c) 0) :
    projectTrunc P h ((At.boundaries (P.truncW c) (P.truncD c) 0).mkQ x) =
      P.truncπ h x.val := rfl

theorem projectTrunc_cut (x : H (side P) 0) :
    projectTrunc P h ((P.cutArrow c).onH 0 x) = project P x := by
  obtain ⟨x,rfl⟩ := (At.boundaries P.weight P.dQ 0).mkQ_surjective x
  rw [StrictDG.onH_mk,projectTrunc_mk,project_mk]
  exact P.truncπ_mk h x.val

theorem projectTrunc_bijective (a : HHSemi.Presents P) :
    Function.Bijective (projectTrunc P h) := by
  apply (Function.Bijective.of_comp_iff _ (P.cohomology_bijective c 0 h)).mp
  have e : ⇑(projectTrunc P h) ∘ ⇑(P.cohomologyProjection c 0) = project P :=
    funext (projectTrunc_cut P h)
  exact (congrArg Function.Bijective e).mpr (project_bijective P a)

namespace Zigzag
variable (p : Zigzag (side P₁) (side P₂)) (φ : R ≃ₐ[k] S)

theorem cut_over :
    (∀ z, projectTrunc P₂ h ((p.cut c).equiv 0 z) = φ (projectTrunc P₁ h z)) ↔
    (∀ z, project P₂ (p.equiv 0 z) = φ (project P₁ z)) := by
  have eq (z : H (side P₁) 0) :
      projectTrunc P₂ h ((p.cut c).equiv 0 ((P₁.cutArrow c).onH 0 z)) =
        project P₂ (p.equiv 0 z) := by
    rw [cut_H _ h le_rfl,projectTrunc_cut]
  constructor
  · intro e z
    rw [← eq z,e,projectTrunc_cut]
  · intro e z
    have sur : Function.Surjective ((P₁.cutArrow c).onH 0) :=
      (P₁.cohomology_bijective c 0 h).surjective
    obtain ⟨x,rfl⟩ := sur z
    rw [eq,e,projectTrunc_cut]

theorem first_H0 (x : H (side P₁) 0) :
    (p.cut (-1)).equiv 0 ((P₁.cutArrow (-1)).onH 0 x) =
    (P₂.cutArrow (-1)).onH 0 (p.equiv 0 x) :=
  p.cut_H (by decide) le_rfl x

theorem first_Hneg (x : H (side P₁) (-1)) :
    (p.cut (-1)).equiv (-1) ((P₁.cutArrow (-1)).onH (-1) x) =
    (P₂.cutArrow (-1)).onH (-1) (p.equiv (-1) x) :=
  p.cut_H le_rfl (by decide) x

end Zigzag

end HigherReconstruction.HHPrimitive.COS
