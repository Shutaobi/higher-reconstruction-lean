import HigherReconstruction.PeifferCorner
import Mathlib.RingTheory.Finiteness.Projective

/-! # The exact functor (−)e on actual right End-modules

Write Λ for End_T G, where C specifies the split T-summand, and use
left modules over Λᵐᵒᵖ. The projector is not treated as central in Λ.
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Corner
open MulOpposite
universe u v
variable {T G : Type u} [CommRing T] [AddCommGroup G] [Module T G]
    (C : Corner T G)

variable {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module T X] [Module T Y] [Module T Z]
  [Module (Module.End T G)ᵐᵒᵖ X] [Module (Module.End T G)ᵐᵒᵖ Y]
  [Module (Module.End T G)ᵐᵒᵖ Z]
  [IsScalarTower T (Module.End T G)ᵐᵒᵖ X] [IsScalarTower T (Module.End T G)ᵐᵒᵖ Y]
  [IsScalarTower T (Module.End T G)ᵐᵒᵖ Z]


def cutE (X : Type u) [AddCommGroup X] [Module T X]
    [Module (Module.End T G)ᵐᵒᵖ X] [IsScalarTower T (Module.End T G)ᵐᵒᵖ X] :
    Submodule T X where
  carrier := { x | op C.e • x = x }
  zero_mem' := smul_zero _
  add_mem' := fun {x y} hx hy => by
    change op C.e • (x+y) = x+y
    change op C.e • x = x at hx
    change op C.e • y = y at hy
    rw [smul_add,hx,hy]
  smul_mem' := by
    intro t x hx
    change op C.e • (t • x) = t • x
    change op C.e • x = x at hx
    rw [← IsScalarTower.algebraMap_smul (Module.End T G)ᵐᵒᵖ t x,← mul_smul,
      ← Algebra.commutes,mul_smul,hx]

theorem cut_mem (x : X) : x ∈ C.cutE X ↔ op C.e • x = x := Iff.rfl

def project : X →ₗ[T] C.cutE X where
  toFun x := ⟨op C.e • x,by
    rw [cut_mem,← mul_smul,← op_mul,C.e_idem]⟩
  map_add' _ _ := Subtype.ext (smul_add _ _ _)
  map_smul' t x := by
    apply Subtype.ext
    change op C.e • (t • x) = t • (op C.e • x)
    rw [← IsScalarTower.algebraMap_smul (Module.End T G)ᵐᵒᵖ t x,← mul_smul,
      ← Algebra.commutes,mul_smul,IsScalarTower.algebraMap_smul]

theorem project_retract (x : C.cutE X) : C.project x.val = x := Subtype.ext x.property

def cutMap (f : X →ₗ[(Module.End T G)ᵐᵒᵖ] Y) : C.cutE X →ₗ[T] C.cutE Y where
  toFun x := ⟨f x.val, by rw [cut_mem,← map_smul,(C.cut_mem _).mp x.property]⟩
  map_add' _ _ := Subtype.ext (map_add f _ _)
  map_smul' t x := Subtype.ext ((f.restrictScalars T).map_smul t x.val)

theorem cut_inj {f : X →ₗ[(Module.End T G)ᵐᵒᵖ] Y} (hf : Function.Injective f) :
    Function.Injective (C.cutMap f) :=
  fun _ _ e => Subtype.ext (hf (congrArg Subtype.val e))

theorem cut_onto {f : X →ₗ[(Module.End T G)ᵐᵒᵖ] Y} (hf : Function.Surjective f) :
    Function.Surjective (C.cutMap f) := by
  intro y
  obtain ⟨x,hx⟩ := hf y.val
  refine ⟨C.project x,Subtype.ext ?_⟩
  change f (op C.e • x) = y.val
  rw [map_smul,hx,(C.cut_mem _).mp y.property]

theorem cut_exact {f : X →ₗ[(Module.End T G)ᵐᵒᵖ] Y}
    {g : Y →ₗ[(Module.End T G)ᵐᵒᵖ] Z}
    (exactness : ∀ y, g y = 0 ↔ ∃ x, f x = y) (y : C.cutE Y) :
    C.cutMap g y = 0 ↔ ∃ x, C.cutMap f x = y := by
  constructor
  · intro e
    obtain ⟨x,hx⟩ := (exactness y.val).mp (congrArg Subtype.val e)
    refine ⟨C.project x,Subtype.ext ?_⟩
    change f (op C.e • x) = y.val
    rw [map_smul,hx,(C.cut_mem _).mp y.property]
  · rintro ⟨x,hx⟩
    exact Subtype.ext ((exactness _).mpr ⟨x.val,congrArg Subtype.val hx⟩)

#print axioms cut_exact
#print axioms cut_onto
end HigherReconstruction.FiniteQuotient.Corner

