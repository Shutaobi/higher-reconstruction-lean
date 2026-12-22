import HigherReconstruction.D5GeoSimpleMatrix
import HigherReconstruction.D5GeoMOVSpaces

/-! The dimension vector is measured on the actual marked projectors. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Simples
open HHPrimitive
universe u
variable {F B S : Type u} [Field F] [Ring B] [Algebra F B]
    [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S]

open Moment

variable {b : Weyl.Vec F} (D : Diagram b B)

def space (S : Type u) [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S]
    (i : Moment.V) : Submodule F S := LinearMap.range (act F B S (D.E i))

def vdim (S : Type u) [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S] :
    Moment.V → ℕ := fun i => Module.finrank F (space D S i)

theorem hit {j : Moment.V} {x : S} (hx : x ∈ space D S j) (i : Moment.V) :
    D.E i • x = if j=i then x else 0 := by
  obtain ⟨y,rfl⟩ := hx
  change D.E i • D.E j • y = if j=i then D.E j • y else 0
  rw [← mul_smul,D.ortho]
  by_cases he : i=j
  · subst j; rw [if_pos rfl,if_pos rfl]
  · rw [if_neg he,zero_smul,if_neg (Ne.symm he)]

def vertices (S : Type u) [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S]
    (one : ∑ i, D.E i=1) : S ≃ₗ[F] (∀ i, space D S i) where
  toFun x i := ⟨D.E i • x,⟨x,rfl⟩⟩
  invFun y := ∑ i, (y i).val
  left_inv x := by change ∑ i, D.E i • x=x;rw [← Finset.sum_smul,one,one_smul]
  right_inv y := by
    funext i
    apply Subtype.ext
    change D.E i • ∑ j, (y j).val = (y i).val
    rw [Finset.smul_sum]
    simp only [fun j => hit D (y j).property i,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  map_add' x y := funext fun i => Subtype.ext (smul_add (D.E i) x y)
  map_smul' c x := funext fun i => Subtype.ext (smul_comm (D.E i) c x)

theorem total (S : Type u) [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S]
    [Module.Finite F S] (one : ∑ i, D.E i=1) : Module.finrank F S=∑ i, vdim D S i := by
  rw [(vertices D S one).finrank_eq,Module.finrank_pi_fintype]
  rfl

end Simples
end HigherReconstruction.D5Contact.Formal.Geometry
