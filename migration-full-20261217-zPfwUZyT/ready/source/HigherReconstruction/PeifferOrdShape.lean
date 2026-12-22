import HigherReconstruction.PeifferOrdinaryExt
import HigherReconstruction.PeifferSyzygy

/-! # Ordinary algebra input to the dg K-projectivity calculation
No positivity restrictions on acyclic test objects are needed. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.Ord
open HHPrimitive COS HHBarMap MulOpposite
open BarTriangular
universe u
variable {k Λ I X Y : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  {M : Model k I Λ} {P : DGSide M Λ}
  [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X] [IsScalarTower k Λᵐᵒᵖ X]
  [AddCommGroup Y] [Module k Y]

structure Shape (P : DGSide M Λ) : Prop where
  zero : P.dQ = 0
  whole : P.weight 0 = ⊤
  id : ∀ a, P.π a = a

theorem shape (k Λ : Type u) [Field k] [Ring Λ] [Algebra k Λ] [Nontrivial Λ] :
    Shape (algebra k Λ) where
  zero := (basis k Λ).dQ_eq (augmentation k Λ)
  whole := ((basis k Λ).weight_eq (augmentation k Λ) 0).trans (by change weight k Λ 0 = ⊤; simp [weight])
  id _ := rfl

variable (h : Shape P) (W : Target P Y)

def opp (D : RightAct k Λ Y) : Module Λᵐᵒᵖ Y where
  smul b x := D.act (unop b) x
  mul_smul b c x := D.mul (unop c) (unop b) x
  one_smul := D.one
  add_smul b c x := by
    change D.act (unop (b+c)) x = D.act (unop b) x + D.act (unop c) x
    rw [unop_add,map_add,LinearMap.add_apply]
  zero_smul x := by change D.act 0 x = 0; rw [map_zero];rfl
  smul_zero b := map_zero (D.act (unop b))
  smul_add b x y := map_add (D.act (unop b)) x y

theorem opp_tower (D : RightAct k Λ Y) : letI := opp D; IsScalarTower k Λᵐᵒᵖ Y := by
  letI := opp D
  apply IsScalarTower.of_algebraMap_smul
  intro c x
  change D.act (algebraMap k Λ c) x = c • x
  rw [Algebra.algebraMap_eq_smul_one,map_smul,LinearMap.smul_apply,D.one]

include h in
theorem closed {j : ℤ} {x : Y} (hx : x ∈ W.weight j) (b : Λ) :
    W.action.act b x ∈ W.weight j := by
  have e := W.act_weight hx (show b ∈ P.weight 0 from by rw [h.whole]; exact Submodule.mem_top)
  rwa [add_zero] at e

include h in
theorem deriv {j : ℤ} {x : Y} (hx : x ∈ W.weight j) (b : Λ) :
    W.δ (W.action.act b x) = W.action.act b (W.δ x) := by
  rw [W.leibniz j x hx b,h.zero,LinearMap.zero_apply,map_zero,LinearMap.zero_apply,smul_zero,add_zero]

#print axioms shape
#print axioms opp_tower
#print axioms closed
#print axioms deriv
end HigherReconstruction.PeifferBar.NCCR.Ord

