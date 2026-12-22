import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace

/-! One finite-basis trace for the literal old-BX fibre module. The
rectangular trace identity evaluates an actual split projector; no
projectivity or rank of any chosen geometric object is inferred here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine

universe u v w x y
variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {I : Type w} [Fintype I] [DecidableEq I]

def nativeActualBasisMatrixTrace (b : Module.Basis I R M) : Module.End R M →ₗ[R] R :=
  (Matrix.traceLinearMap I R R).comp (LinearMap.toMatrix b b).toLinearMap

theorem nativeActualBasisMatrixTrace_commutator (b : Module.Basis I R M)
    (a z : Module.End R M) :
    nativeActualBasisMatrixTrace b (a * z - z * a) = 0 := by
  change Matrix.trace (LinearMap.toMatrix b b (a * z - z * a)) = 0
  rw [map_sub, LinearMap.toMatrix_mul b a z, LinearMap.toMatrix_mul b z a, Matrix.trace_sub]
  exact sub_eq_zero.mpr (Matrix.trace_mul_comm _ _)

theorem nativeActualBasisMatrixTrace_retract
    {N : Type x} [AddCommGroup N] [Module R N] {J : Type y} [Fintype J]
    (b : Module.Basis I R M) (e : Module.Basis J R N)
    (i : N →ₗ[R] M) (p : M →ₗ[R] N) (h : p.comp i = LinearMap.id) :
    nativeActualBasisMatrixTrace b (i.comp p) = (Fintype.card J : R) := by
  classical
  change Matrix.trace (LinearMap.toMatrix b b (i.comp p)) = _
  calc
    _ = Matrix.trace (LinearMap.toMatrix e b i * LinearMap.toMatrix b e p) :=
      congrArg Matrix.trace (LinearMap.toMatrix_comp b e b i p)
    _ = Matrix.trace (LinearMap.toMatrix b e p * LinearMap.toMatrix e b i) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace (LinearMap.toMatrix e e (p.comp i)) :=
      congrArg Matrix.trace (LinearMap.toMatrix_comp e b e p i).symm
    _ = _ := by rw [h, LinearMap.toMatrix_id, Matrix.trace_one]

theorem nativeActualBasisMatrixTrace_idempotent
    {J : Type y} [Fintype J] (b : Module.Basis I R M) (a : Module.End R M)
    (ha : a * a = a) (e : Module.Basis J R (LinearMap.range a)) :
    nativeActualBasisMatrixTrace b a = (Fintype.card J : R) := by
  let i : LinearMap.range a →ₗ[R] M := (LinearMap.range a).subtype
  let p : M →ₗ[R] LinearMap.range a := LinearMap.rangeRestrict a
  have hi : i.comp p = a := by
    apply LinearMap.ext
    intro z
    rfl
  have hp : p.comp i = LinearMap.id := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change a (z : M) = (z : M)
    obtain ⟨k, hk⟩ := LinearMap.mem_range.mp z.property
    rw [← hk]
    exact DFunLike.congr_fun ha k
  calc
    _ = nativeActualBasisMatrixTrace b (i.comp p) :=
      congrArg (nativeActualBasisMatrixTrace b) hi.symm
    _ = _ := nativeActualBasisMatrixTrace_retract b e i p hp

#print axioms nativeActualBasisMatrixTrace_commutator
#print axioms nativeActualBasisMatrixTrace_retract
#print axioms nativeActualBasisMatrixTrace_idempotent
end HigherReconstruction.D5ActualAffine
end
