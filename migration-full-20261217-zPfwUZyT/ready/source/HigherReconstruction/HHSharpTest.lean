import HigherReconstruction.HHSharpAll

/-! # Bundle the singleton comparison before specializing the large concrete algebras. -/
noncomputable section
namespace HigherReconstruction.HHSharp
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J Q R A V : Type u} [Field k] [Ring Q] [Algebra k Q] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]
  {M : Model k A R} {P : DGSide M Q}

namespace Unique
open HigherReconstruction.HHPrimitive
open MulOpposite

variable {B Q' : Type u} [Ring Q'] [Algebra k Q'] {N : Model k B R} {P' : DGSide N Q'}
  (C : Cells P I) (D : Cells P' J)

theorem cells_above (loc : Local C.residue) (d : ℤ)
    (a : ∀ p, d < p → Subsingleton (C.Ext p)) : Intrinsic.Above P d :=
  above P C.residue loc d a

theorem cells_matrix (loc : Local C.residue) (same : D.residue = C.residue) (d : ℤ)
    (eq : Module.finrank k (C.Ext d) = Module.finrank k (D.Ext d)) :
    Intrinsic.Matrix P P' d := by
  apply matrix P C.residue loc P' d
  unfold Cells.Ext at eq
  rw [same] at eq
  exact eq

theorem cells_distinct [IsSimpleModule Rᵐᵒᵖ Rᵐᵒᵖ]
    (loc : Local C.residue) (same : D.residue = C.residue) (d : ℤ)
    (z : Subsingleton (C.Ext d)) (f : Module.finrank k (D.Ext d) = 1) :
    ¬ Intrinsic.Matrix P P' d := by
  intro h
  have e := h Rᵐᵒᵖ Rᵐᵒᵖ
  have p := ext P C.residue loc Rᵐᵒᵖ Rᵐᵒᵖ d
  have q := ext P' C.residue loc Rᵐᵒᵖ Rᵐᵒᵖ d
  have g : Module.finrank k (C.Ext d) = Module.finrank k (D.Ext d) := by
    unfold Cells.Ext
    rw [same]
    exact p.finrank_eq.symm.trans (e.trans q.finrank_eq)
  rw [Module.finrank_zero_of_subsingleton,f] at g
  exact zero_ne_one g

theorem op_simple (k : Type u) [Field k] : IsSimpleModule kᵐᵒᵖ kᵐᵒᵖ := by
  apply isSimpleModule_self_iff_isUnit.mpr
  refine ⟨inferInstance,?_⟩
  intro x hx
  have h : x.unop ≠ 0 := fun e => hx (unop_injective e)
  exact ⟨⟨x,op x.unop⁻¹,by
    apply unop_injective
    rw [unop_mul,unop_op,inv_mul_cancel₀ h,unop_one],by
    apply unop_injective
    rw [unop_mul,unop_op,mul_inv_cancel₀ h,unop_one]⟩,rfl⟩

end Unique

end HigherReconstruction.HHSharp
