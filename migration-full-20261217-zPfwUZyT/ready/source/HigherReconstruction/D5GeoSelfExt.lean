import HigherReconstruction.HHPrimitiveSchur
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
A degree-one model for self-extensions. Cocycles are the off-diagonal
entries in a two-by-two upper triangular action on S ⊕ S, coboundaries
are precisely changes of the off-diagonal splitting. We use this
model to state the external CBK dimension formula independently
of any semisimplicity claim.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Simples
open HHPrimitive
universe u
variable {F B S : Type u} [Field F] [Ring B] [Algebra F B]
    [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S]

def cocycles (F B S : Type u) [Field F] [Ring B] [Algebra F B]
    [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S] :
    Submodule F (B →ₗ[F] S →ₗ[F] S) where
  carrier := {d | ∀ (a b : B) (x : S), d (a*b) x = a • d b x + d a (b • x)}
  zero_mem' := by intro a b x; simp
  add_mem' {d g} hd hg := by
    intro a b x
    simp only [LinearMap.add_apply,hd a b x,hg a b x,smul_add]
    abel
  smul_mem' c d hd := by
    intro a b x
    simp only [LinearMap.smul_apply,hd a b x,smul_add,smul_comm c a]

def defect {M : Type u} [AddCommGroup M] [Module F M] [Module B M] [IsScalarTower F B M]
    (j : S →ₗ[F] M) : B →ₗ[F] S →ₗ[F] M :=
  LinearMap.mk₂ F (fun a x => a • j x - j (a • x))
    (by intro a b x; dsimp only; rw [add_smul,add_smul,map_add]; abel)
    (by intro c a x; dsimp only; rw [smul_assoc,smul_assoc,map_smul,smul_sub])
    (by intro a x y; dsimp only; rw [map_add,smul_add,smul_add,map_add]; abel)
    (by intro c a x; dsimp only; rw [map_smul,smul_comm a c,smul_comm a c,map_smul,smul_sub])

theorem defect_law {M : Type u} [AddCommGroup M] [Module F M] [Module B M] [IsScalarTower F B M]
    (j : S →ₗ[F] M) (a b : B) (x : S) :
    defect (B:=B) j (a*b) x = a • defect j b x + defect j a (b • x) := by
  change (a*b) • j x-j ((a*b) • x) = a • (b • j x-j (b • x))+(a • j (b • x)-j (a • b • x))
  rw [mul_smul,mul_smul,smul_sub]
  abel

def inner (F B S : Type u) [Field F] [Ring B] [Algebra F B]
    [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S] :
    (S →ₗ[F] S) →ₗ[F] cocycles F B S where
  toFun j := ⟨defect j,defect_law j⟩
  map_add' j k := by
    apply Subtype.ext
    refine LinearMap.ext fun a => LinearMap.ext fun x => ?_
    change a • (j x+k x)-(j (a • x)+k (a • x)) =
      (a • j x-j (a • x))+(a • k x-k (a • x))
    rw [smul_add]
    abel
  map_smul' c j := by
    apply Subtype.ext
    refine LinearMap.ext fun a => LinearMap.ext fun x => ?_
    change a • (c • j x) - c • j (a • x) = c • (a • j x-j (a • x))
    rw [smul_comm a c,smul_sub]

def boundaries (F B S : Type u) [Field F] [Ring B] [Algebra F B]
    [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S] :
    Submodule F (cocycles F B S) where
  carrier := Set.range (inner F B S)
  zero_mem' := ⟨0,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨j,rfl⟩ ⟨k,rfl⟩
    exact ⟨j+k,map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨j,rfl⟩
    exact ⟨c • j,map_smul _ _ _⟩

abbrev modImage {V : Type u} [AddCommGroup V] [Module F V] (m : Submodule F V) := V ⧸ m

abbrev ExtOne (F B S : Type u) [Field F] [Ring B] [Algebra F B]
    [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S] :=
  modImage (V:=↥(cocycles F B S)) (F:=F) (boundaries F B S)

theorem inner_of_dim [Module.Finite F B] [Module.Finite F S]
    (dim : Module.finrank F (ExtOne F B S)=0) (d : cocycles F B S) :
    ∃ j : S →ₗ[F] S, ∀ a x, d.val a x=a • j x-j (a • x) := by
  letI : Subsingleton (ExtOne F B S) := Module.finrank_zero_iff.mp dim
  have e : (boundaries F B S).mkQ d=0 := Subsingleton.elim _ _
  obtain ⟨j,rfl⟩ := (Submodule.Quotient.mk_eq_zero _).mp e
  exact ⟨j,fun _ _ => rfl⟩

end Simples
end HigherReconstruction.D5Contact.Formal.Geometry
