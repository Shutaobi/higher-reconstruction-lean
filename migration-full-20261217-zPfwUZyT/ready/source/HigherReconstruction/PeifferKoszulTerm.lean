import HigherReconstruction.PeifferKoszulLength
import HigherReconstruction.PeifferOrdBound

/-! # Homogeneous terms of an ordinary K-projective resolution
A term realizes precisely a given homogeneous summand, not merely a
vector-space isomorphism of its cohomology groups. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.Ord
open HHPrimitive HHBarMap HHArityCone MulOpposite
universe u
variable {k Λ I X Y F : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  {M : Model k I Λ} {P : DGSide M Λ}
  [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X] [IsScalarTower k Λᵐᵒᵖ X]
  [AddCommGroup F] [Module k F] [Module Λᵐᵒᵖ F] [IsScalarTower k Λᵐᵒᵖ F]
  [AddCommGroup Y] [Module k Y] [Module Λᵐᵒᵖ Y] [IsScalarTower k Λᵐᵒᵖ Y]

structure Term (D : Resolution P (rightAct k Λ X)) (n : ℤ)
    (F : Type u) [AddCommGroup F] [Module k F] [Module Λᵐᵒᵖ F] where
  i : F →ₗ[k] D.X
  π : D.X →ₗ[k] F
  ret : ∀ x, π (i x) = x
  at_degree : ∀ x, i x ∈ D.dg.weight (-n)
  recover : ∀ z ∈ D.dg.weight (-n), i (π z) = z
  kills : ∀ j : ℤ, j ≠ -n → ∀ z ∈ D.dg.weight j, π z = 0
  i_act : ∀ b x, i (op b • x) = D.dg.action.act b (i x)
  π_act : ∀ b z, π (D.dg.action.act b z) = op b • π z

namespace Term
variable {D : Resolution P (rightAct k Λ X)} {n : ℤ} (m : Term D n F) (h : Shape P)

def toHom (f : resolvedCochains D (rightAct k Λ Y) n) : F →ₗ[Λᵐᵒᵖ] Y where
  toFun x := f.val (m.i x)
  map_add' x y := by rw [map_add,map_add]
  map_smul' b x := by
    obtain ⟨a,rfl⟩ := op_surjective b
    rw [m.i_act,f.property.1,h.id]
    rfl

def ofHom (f : F →ₗ[Λᵐᵒᵖ] Y) : resolvedCochains D (rightAct k Λ Y) n :=
  ⟨(f.restrictScalars k).comp m.π, by
    constructor
    · intro z b
      change f (m.π (D.dg.action.act b z)) = op (P.π b) • f (m.π z)
      rw [m.π_act,map_smul,h.id]
    · intro j hj z hz
      change f (m.π z) = 0
      rw [m.kills j hj z hz,map_zero]⟩

def cochains (Y : Type u) [AddCommGroup Y] [Module k Y] [Module Λᵐᵒᵖ Y]
    [IsScalarTower k Λᵐᵒᵖ Y] :
    resolvedCochains D (rightAct k Λ Y) n ≃ₗ[k] (F →ₗ[Λᵐᵒᵖ] Y) where
  toFun := m.toHom h
  invFun := m.ofHom h
  left_inv f := by
    apply Subtype.ext
    apply D.ext_grade
    intro j z hz
    change f.val (m.i (m.π z)) = f.val z
    by_cases e : j = -n
    · subst j; rw [m.recover _ hz]
    · rw [m.kills j e z hz,map_zero,map_zero,f.property.2 _ e z hz]
  right_inv f := LinearMap.ext fun x => congrArg f (m.ret x)
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

#print axioms cochains
end Term
end HigherReconstruction.PeifferBar.NCCR.Ord
