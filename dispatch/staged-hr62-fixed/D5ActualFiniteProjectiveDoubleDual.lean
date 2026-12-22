import HigherReconstruction.D5GeoSelfDual
import Mathlib.Algebra.Module.Projective

/-! Finite projective reflexivity with the already pinned dual
definitions: prove it on the finite free module of the actual
projective retract. No identification of a projective module with
its first dual and no download of an unpinned library module. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.D5ActualAffine
universe u v w
variable {R : Type u} [CommRing R] {I : Type v} [Fintype I] [DecidableEq I]

private abbrev tupleUnit (i : I) : I → R := Pi.single i (1 : R)
private abbrev tupleCoordinate (i : I) : Module.Dual R (I → R) := LinearMap.proj i

private theorem tuple_expand (x : I → R) :
    (∑ i : I, x i • tupleUnit i) = x := by
  funext k
  simp [tupleUnit, Pi.single_apply, mul_ite]

private theorem tuple_dual_expand (f : Module.Dual R (I → R)) :
    (∑ i : I, f (tupleUnit i) • tupleCoordinate i) = f := by
  apply LinearMap.ext
  intro x
  have h := congrArg f (tuple_expand x)
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  calc
    _ = ∑ i : I, f (tupleUnit i) * x i := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    _ = ∑ i : I, x i * f (tupleUnit i) := Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    _ = f x := h

theorem actualFiniteTuple_reflexive (R : Type u) [CommRing R] (I : Type v) [Fintype I] [DecidableEq I] :
    Module.IsReflexive R (I → R) := by
  constructor
  constructor
  · intro x y h
    funext i
    exact congrArg (fun g : Module.Dual R (Module.Dual R (I → R)) => g (tupleCoordinate i)) h
  · intro f
    let x (i : I) : R := f (tupleCoordinate i)
    refine ⟨x, LinearMap.ext ?_⟩
    intro g
    have hg := tuple_dual_expand g
    calc
      _ = g x := rfl
      _ = (∑ i : I, g (tupleUnit i) • tupleCoordinate i) x :=
        congrArg (fun h : Module.Dual R (I → R) => h x) hg.symm
      _ = ∑ i : I, g (tupleUnit i) * f (tupleCoordinate i) := by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, x, tupleCoordinate]
      _ = f (∑ i : I, g (tupleUnit i) • tupleCoordinate i) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = f g := congrArg f hg

theorem actualFiniteProjective_reflexive (R : Type u) [CommRing R] (M : Type w)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    Module.IsReflexive R M := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  letI : Module.IsReflexive R (Fin n → R) := actualFiniteTuple_reflexive R (Fin n)
  exact Module.IsReflexive.of_split g f hg

#print axioms actualFiniteTuple_reflexive
#print axioms actualFiniteProjective_reflexive
end HigherReconstruction.D5ActualAffine
end
