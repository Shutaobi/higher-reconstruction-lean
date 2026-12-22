import HigherReconstruction.HHSharpIntrinsic

/-! # The residue k actually occurs in the quantification over simple right modules. -/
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

open HigherReconstruction.HHPrimitive
open MulOpposite

namespace Unique

variable (e : R →ₐ[k] k)

def opposite : Rᵐᵒᵖ →+* k where
  toFun a := e a.unop
  map_zero' := by rw [unop_zero,map_zero]
  map_one' := by rw [unop_one,map_one]
  map_add' _ _ := by rw [unop_add,map_add]
  map_mul' _ _ := by rw [unop_mul,map_mul,mul_comm]

abbrev via : Module Rᵐᵒᵖ k := Module.compHom k (opposite e)

theorem via_tower : letI := via e; IsScalarTower k Rᵐᵒᵖ k := by
  letI := via e
  apply IsScalarTower.of_algebraMap_smul
  intro c x
  change e (algebraMap k R c) * x = c * x
  rw [e.commutes]
  rfl

theorem via_simple : letI := via e; IsSimpleModule Rᵐᵒᵖ k := by
  letI := via e
  apply isSimpleModule_iff_toSpanSingleton_surjective.mpr
  refine ⟨inferInstance,fun x hx y => ⟨op (algebraMap k R (y*x⁻¹)),?_⟩⟩
  change e (algebraMap k R (y*x⁻¹)) * x = y
  rw [e.commutes]
  change y*x⁻¹*x = y
  rw [mul_assoc,inv_mul_cancel₀ hx,mul_one]

end Unique

namespace Laurent

variable {D : Grading k Q (O k)} (B : Parameter D)
variable (S T : Type u) [AddCommGroup S] [Module k S] [Module (O k)ᵐᵒᵖ S]
  [IsScalarTower k (O k)ᵐᵒᵖ S] [IsSimpleModule (O k)ᵐᵒᵖ S]
  [AddCommGroup T] [Module k T] [Module (O k)ᵐᵒᵖ T]
  [IsScalarTower k (O k)ᵐᵒᵖ T] [IsSimpleModule (O k)ᵐᵒᵖ T]

def Two (D : Grading k Q (O k)) : Prop :=
  Module.finrank k (Intrinsic.Ext D.side S T 0) = 1 ∧
  Module.finrank k (Intrinsic.Ext D.side S T 1) = 1 ∧
  ∀ p, p ≠ 0 → p ≠ 1 → Subsingleton (Intrinsic.Ext D.side S T p)

theorem all_pairs (h : B.Pattern) : Two S T D := by
  let e := Unique.ext D.side (residue k) (Unique.power_local k) S T
  refine ⟨(e 0).finrank_eq.trans h.1,(e 1).finrank_eq.trans h.2.1,?_⟩
  intro p p0 p1
  exact ⟨fun x y => (e p).injective ((h.2.2 p p0 p1).elim _ _)⟩

variable (k) (d : ℤ) (hd : 2 ≤ d)

theorem actual_simple :
    letI := Unique.via (residue k)
    letI := Unique.via_tower (residue k)
    IsSimpleModule (O k)ᵐᵒᵖ k ∧ Two k k (plain k) ∧ Two k k (graded k d hd) := by
  letI := Unique.via (residue k)
  letI := Unique.via_tower (residue k)
  letI := Unique.via_simple (residue k)
  exact ⟨inferInstance,all_pairs (plainParam k) k k (plain_ext k),
    all_pairs (param k d hd) k k (tensor_ext k d hd)⟩

end Laurent

end HigherReconstruction.HHSharp
