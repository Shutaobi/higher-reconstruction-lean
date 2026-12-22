import HigherReconstruction.PeifferNodeChange

/-! # Semilinear base change and its specification on every tensor -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Change
open TensorProduct
universe u
variable {D R L N : Type u} [CommRing D] [CommRing R]
  [AddCommGroup L] [Module D L] [AddCommGroup N] [Module R N]
  (p : D →+* R) (f : L →ₛₗ[p] N)

def Identified : Prop :=
  letI : Algebra D R := p.toAlgebra
  ∃ e : R ⊗[D] L ≃ₗ[R] N, ∀ (r : R) (l : L), e (r ⊗ₜ[D] l) = r • f l

theorem identify (x y : L) (u v w : D)
    (gen : ∀ z : L, ∃ a b : D, a • x + b • y = z)
    (wx : w • x = u • y) (vx : v • x = w • y)
    (gen' : ∀ z : N, ∃ a b : R, a • f x + b • f y = z)
    (rel : ∀ a b : R, a • f x = b • f y →
      ∃ c d : R, a = p w * c+p v * d ∧ b = p u * c+p w * d) :
    Identified p f := by
  letI : Algebra D R := p.toAlgebra
  letI : Module D N := Module.compHom N p
  letI : IsScalarTower D R N := ⟨fun d r n => mul_smul (p d) r n⟩
  let g : L →ₗ[D] N := {
    toFun := f
    map_add' := map_add f
    map_smul' := f.map_smulₛₗ }
  have h := bijective g x y u v w gen wx vx gen' rel
  exact ⟨LinearEquiv.ofBijective _ h,fun r l => pure g r l⟩

theorem regular (p : D →+* R) :
    Identified p (p.toSemilinearMap) := by
  letI : Algebra D R := p.toAlgebra
  refine ⟨AlgebraTensorModule.rid D R R,fun r l => ?_⟩
  change l • r = r * p l
  rw [Algebra.smul_def,mul_comm]
  rfl

#print axioms identify
#print axioms regular
end HigherReconstruction.ResidueDual.Node.Change

