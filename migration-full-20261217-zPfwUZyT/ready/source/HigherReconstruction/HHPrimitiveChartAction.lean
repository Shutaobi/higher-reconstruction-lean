import HigherReconstruction.HHPrimitiveCharts

/-!
# §4: linear coordinate operations for Critical.Realization

In these coordinates all prescribed first-summand changes come from
actual cycles, and equality after translation is tested by applying
an honest linear equivalence of Hom spaces.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open Module HigherReconstruction.Spine.Critical HigherReconstruction.Spine
universe u
variable {k U W Z Y : Type u} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z] [AddCommGroup Y] [Module k Y]

namespace Charts
variable {X : U →ₗ[k] W} {D : Z →ₗ[k] Y}
  {E : LinearMap.ker D →ₗ[k] W} (χ : Charts X E)

def transport (X' : U →ₗ[k] W) : Vec k χ.m χ.r →ₗ[k] Vec k χ.m χ.r :=
  χ.target.symm.toLinearMap.comp (X'.comp χ.source.toLinearMap)

def block : Block k χ.m χ.m χ.r := ⟨χ.transport X, χ.quotient⟩

/-- Outside cycles no value is used by Critical.Realization. -/
def eval (z : Z) : Fin χ.m → k := by
  classical
  exact if h : z ∈ LinearMap.ker D then (χ.target.symm (E ⟨z,h⟩)).1 else 0

theorem eval_closed (z : Z) (hz : D z = 0) :
    χ.target (χ.eval z, 0) = E ⟨z,LinearMap.mem_ker.mpr hz⟩ := by
  let x : LinearMap.ker D := ⟨z,LinearMap.mem_ker.mpr hz⟩
  have h : (χ.target.symm (E x)).2 = 0 :=
    (χ.image _).mp (by rw [χ.target.apply_symm_apply]; exact LinearMap.mem_range_self _ _)
  apply χ.target.symm.injective
  rw [χ.target.symm_apply_apply]
  apply Prod.ext
  · unfold eval
    split
    · rfl
    · exact False.elim (by apply ‹z ∉ LinearMap.ker D›; exact LinearMap.mem_ker.mpr hz)
  · exact h.symm

theorem ontoImage (w : Fin χ.m → k) : ∃ z, D z = 0 ∧ χ.eval z = w := by
  obtain ⟨x,hx⟩ := (χ.image (w,0)).mpr rfl
  have h : D x.val = 0 := LinearMap.mem_ker.mp x.property
  have eq := χ.target.injective ((χ.eval_closed x.val h).trans hx)
  exact ⟨x.val,h,congrArg Prod.fst eq⟩

theorem change (X' : U →ₗ[k] W) (x : Vec k χ.m χ.r) (z : Z) (hz : D z = 0)
    (eq : X' (χ.source x) = X (χ.source x) + E ⟨z,LinearMap.mem_ker.mpr hz⟩) :
    χ.transport X' x = χ.block.t x + (χ.eval z,0) := by
  apply χ.target.injective
  change χ.target (χ.target.symm (X' (χ.source x))) =
    χ.target (χ.target.symm (X (χ.source x)) + (χ.eval z,0))
  rw [χ.target.apply_symm_apply,map_add,χ.target.apply_symm_apply,χ.eval_closed z hz,eq]

theorem separate (X' : U →ₗ[k] W) (inj : Function.Injective (χ.transport X'))
    (x : U) (hx : X' x = 0) : x = 0 := by
  apply χ.source.symm.injective
  apply inj
  change χ.target.symm (X' (χ.source (χ.source.symm x))) =
    χ.target.symm (X' (χ.source (χ.source.symm 0)))
  rw [χ.source.apply_symm_apply,χ.source.apply_symm_apply,hx,map_zero X']
end Charts

theorem finite_enveloping {R V : Type u} [Ring R] [Algebra k R]
    [AddCommGroup V] [Module (Env k R) V]
    (finite : letI := leftModule k R V; Module.Finite R V) :
    Module.Finite (Env k R) V := by
  letI := leftModule k R V
  letI : SMul R (Env k R) := ⟨fun r a => leftIncl k R r * a⟩
  letI : IsScalarTower R (Env k R) V := ⟨fun r a v =>
    mul_smul (leftIncl k R r) a v⟩
  letI : Module.Finite R V := finite
  exact Module.Finite.of_restrictScalars_finite R _ _

#print axioms Charts.ontoImage
#print axioms Charts.change
#print axioms Charts.separate
#print axioms finite_enveloping
end HigherReconstruction.HHPrimitive

