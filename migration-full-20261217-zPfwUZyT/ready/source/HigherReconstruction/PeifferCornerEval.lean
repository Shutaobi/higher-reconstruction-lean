import HigherReconstruction.PeifferExactCorner

/-! # Evaluation on the distinguished vector j(1)
Hom_T(G,N) is an actual right End_T(G)-module, by precomposition.
Its e-part is N. For the regular right module this gives Λe ≅ G.
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Corner
open MulOpposite
universe u v
variable {T G : Type u} [CommRing T] [AddCommGroup G] [Module T G]
    (C : Corner T G)

variable (N : Type u) [AddCommGroup N] [Module T N]

def homRight (T G N : Type u) [CommRing T] [AddCommGroup G] [Module T G]
    [AddCommGroup N] [Module T N] :
    Module (Module.End T G)ᵐᵒᵖ (G →ₗ[T] N) where
  smul a f := f.comp a.unop
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_add _ _ _ := rfl
  smul_zero _ := rfl
  add_smul a b f := LinearMap.ext (fun g => map_add f (a.unop g) (b.unop g))
  zero_smul f := LinearMap.ext (fun _ => map_zero f)

attribute [local instance] homRight

theorem homTower (T G N : Type u) [CommRing T] [AddCommGroup G] [Module T G]
    [AddCommGroup N] [Module T N] :
    IsScalarTower T (Module.End T G)ᵐᵒᵖ (G →ₗ[T] N) := by
  apply IsScalarTower.of_algebraMap_smul
  intro t f
  exact LinearMap.ext (fun g => map_smul f t g)

attribute [local instance] homTower

theorem fixed_formula (f : G →ₗ[T] N) (hf : f.comp C.e = f) (x : G) :
    f x = C.p x • f (C.j 1) := by
  calc
    f x = f (C.j (C.p x)) := (LinearMap.congr_fun hf x).symm
    _ = C.p x • f (C.j 1) := by
      rw [← map_smul,← map_smul,smul_eq_mul,mul_one]

def evalHom : C.cutE (G →ₗ[T] N) ≃ₗ[T] N where
  toFun f := f.val (C.j 1)
  invFun x := ⟨C.p.smulRight x,by
    rw [cut_mem]
    apply LinearMap.ext
    intro g
    change C.p (C.j (C.p g)) • x = C.p g • x
    rw [C.split]⟩
  left_inv f := Subtype.ext (LinearMap.ext (fun g =>
    (C.fixed_formula N f.val f.property g).symm))
  right_inv x := by
    change C.p (C.j 1) • x = x
    rw [C.split,one_smul]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def evalRegular : C.cutE (Module.End T G)ᵐᵒᵖ ≃ₗ[T] G where
  toFun f := f.val.unop (C.j 1)
  invFun x := ⟨op (C.p.smulRight x),by
    rw [cut_mem]
    apply unop_injective
    apply LinearMap.ext
    intro g
    change C.p (C.j (C.p g)) • x = C.p g • x
    rw [C.split]⟩
  left_inv f := by
    have hf : f.val.unop.comp C.e = f.val.unop :=
      congrArg unop ((C.cut_mem _).mp f.property)
    exact Subtype.ext (unop_injective (LinearMap.ext
      (fun g => (C.fixed_formula G f.val.unop hf g).symm)))
  right_inv x := by
    change C.p (C.j 1) • x = x
    rw [C.split,one_smul]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

#print axioms evalHom
#print axioms evalRegular
end HigherReconstruction.FiniteQuotient.Corner

