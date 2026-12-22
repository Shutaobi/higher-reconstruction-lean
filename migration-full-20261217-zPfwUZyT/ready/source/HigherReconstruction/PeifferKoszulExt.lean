import HigherReconstruction.PeifferKoszulCoker
import HigherReconstruction.PeifferKoszulModel

/-! # Normalized bar Ext³ is the last cokernel of any length-three projective resolution -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.Ord
open HHPrimitive HHBarMap HHArityCone MulOpposite
universe u
variable {k Λ I X Y F : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  {M : Model k I Λ} {P : DGSide M Λ}
  [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X] [IsScalarTower k Λᵐᵒᵖ X]
  [AddCommGroup F] [Module k F] [Module Λᵐᵒᵖ F] [IsScalarTower k Λᵐᵒᵖ F]
  [AddCommGroup Y] [Module k Y] [Module Λᵐᵒᵖ Y] [IsScalarTower k Λᵐᵒᵖ Y]


open FiniteQuotient
variable {Q R T : Type u}
  [AddCommGroup Q] [Module k Q] [Module Λᵐᵒᵖ Q] [IsScalarTower k Λᵐᵒᵖ Q]
  [AddCommGroup R] [Module k R] [Module Λᵐᵒᵖ R] [IsScalarTower k Λᵐᵒᵖ R]
  [AddCommGroup T] [Module k T] [Module Λᵐᵒᵖ T] [IsScalarTower k Λᵐᵒᵖ T]
  [Module.Projective Λᵐᵒᵖ F] [Module.Projective Λᵐᵒᵖ Q]
  [Module.Projective Λᵐᵒᵖ R] [Module.Projective Λᵐᵒᵖ T]
  (h : Shape P) (L : LengthThree Λᵐᵒᵖ X F Q R T)

set_option maxHeartbeats 1000000

variable [Nontrivial Λ]

def projectTop (Y : Type u) [AddCommGroup Y] [Module k Y] [Module Λᵐᵒᵖ Y] [IsScalarTower k Λᵐᵒᵖ Y] :
    (T →ₗ[Λᵐᵒᵖ] Y) →ₗ[k] Ext k Λ X Y 3 :=
  let sh := shape k Λ
  (normalToResolved (four sh L) (rightAct k Λ Y) 3).symm.toLinearMap.comp
    ((topTerm sh L).cls sh (bounded_four sh L) Y)

theorem projectTop_surjective : Function.Surjective (projectTop (k:=k) L Y) :=
  let sh := shape k Λ
  (normalToResolved (four sh L) (rightAct k Λ Y) 3).symm.surjective.comp
    ((topTerm sh L).onto sh (bounded_four sh L))

theorem projectTop_zero (f : T →ₗ[Λᵐᵒᵖ] Y) :
    projectTop (k:=k) L Y f = 0 ↔ ∃ g : R →ₗ[Λᵐᵒᵖ] Y, g.comp L.d₃ = f := by
  let sh := shape k Λ
  let e := (normalToResolved (four sh L) (rightAct k Λ Y) 3).symm
  change e ((topTerm sh L).cls sh (bounded_four sh L) Y f) = 0 ↔ _
  rw [map_eq_zero_iff _ e.injective]
  exact (topTerm sh L).kernel sh (bounded_four sh L) (previousTerm sh L) L.d₃ (last_map sh L) f

#print axioms projectTop_surjective
#print axioms projectTop_zero
end HigherReconstruction.PeifferBar.NCCR.Ord
