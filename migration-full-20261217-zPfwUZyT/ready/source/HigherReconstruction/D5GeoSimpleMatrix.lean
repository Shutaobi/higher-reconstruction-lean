import HigherReconstruction.D5GeoSimpleLength
import HigherReconstruction.HHBlockField

/-!
Concrete Schur and density arguments. The map to the full matrix ring
is the given action, not an abstractly chosen algebra equivalence.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Simples
open HHPrimitive
universe u
variable {F B S : Type u} [Field F] [Ring B] [Algebra F B]
    [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S]

def act (F B S : Type u) [Field F] [Ring B] [Algebra F B]
    [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S] :
    B →ₐ[F] Module.End F S := Algebra.lsmul F F S

variable [IsSimpleModule B S] [Module.Finite F S] (root : Block.RootCondition F)

include root in
theorem scalars_dim : Module.finrank F (S →ₗ[B] S)=1 := by
  letI := IsSimpleModule.nontrivial B S
  let u := LinearMap.toSpanSingleton F (S →ₗ[B] S) LinearMap.id
  have inj : Function.Injective u := by
    apply (injective_iff_map_eq_zero u).mpr
    intro a ha
    obtain ⟨x,hx⟩ := exists_ne (0:S)
    have h : a • x=0 := DFunLike.congr_fun ha x
    exact (smul_eq_zero.mp h).resolve_right hx
  have surj : Function.Surjective u := by
    intro f
    obtain ⟨c,hc⟩ := schur (Block.eigen root) f
    exact ⟨c,LinearMap.ext fun x => (hc x).symm⟩
  rw [← (LinearEquiv.ofBijective u ⟨inj,surj⟩).finrank_eq,Module.finrank_self]

include root in
theorem full : Function.Surjective (act F B S) := by
  let j : S →ₗ[F] (B →ₗ[B] S) :=
    { toFun := LinearMap.toSpanSingleton B S
      map_add' := fun x y => LinearMap.ext fun a => smul_add a x y
      map_smul' := fun c x => LinearMap.ext fun a => smul_comm a c x }
  have inj : Function.Injective j := by
    intro x y h
    have h' : (1:B) • x=(1:B) • y := DFunLike.congr_fun h (1:B)
    simpa only [one_smul] using h'
  exact evaluation_surjective (Block.eigen root) j inj

variable [Module.Finite F B]

include root in
theorem matrix (unique : UniqueSimple F B S) (dim : Module.finrank F (ExtOne F B S)=0) :
    Function.Bijective (act F B S) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,full root⟩
  intro b hb
  exact faithful unique dim b fun x => DFunLike.congr_fun hb x

end Simples
end HigherReconstruction.D5Contact.Formal.Geometry
