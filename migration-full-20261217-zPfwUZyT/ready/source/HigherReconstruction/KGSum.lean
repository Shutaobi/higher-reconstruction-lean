import HigherReconstruction.DiagonalDGA
import HigherReconstruction.HHCOSPathMap

/-! Totalizing the actual homogeneous DGA: the coproduct, not a product of graded components. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Assemble
open DiagonalTower DiagonalWeights DiagonalDGA HHPrimitive HHBarMap HHBarMap.DGSide BarCoderivation
open scoped DirectSum
universe u v
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 130000
variable {k : Type u} [Field k] (A : DiagonalDGA.Algebra.{u,u} k) {i j l n : ℤ}

abbrev Total := DirectSum ℤ A.c.X

def put (i : ℤ) : A.c.X i →ₗ[k] Total A := DirectSum.lof k ℤ A.c.X i

def fold {U : Type u} [AddCommGroup U] [Module k U]
    (f : ∀ i, A.c.X i →ₗ[k] U) : Total A →ₗ[k] U :=
  DirectSum.toModule k ℤ U f

theorem put_inj (i : ℤ) : Function.Injective (put A i) := by
  intro x y e
  have h := congrArg (fun z : Total A => z i) e
  simpa only [put,DirectSum.lof_apply] using h

theorem fold_put {U : Type u} [AddCommGroup U] [Module k U]
    (f : ∀ i, A.c.X i →ₗ[k] U) (i : ℤ) (x : A.c.X i) :
    fold A f (put A i x) = f i x :=
  by unfold fold put;rw [DirectSum.toModule_lof]

@[elab_as_elim] theorem pieces {P : Total A → Prop} (x : Total A)
    (z : P 0) (g : ∀ i a, P (put A i a))
    (a : ∀ x y, P x → P y → P (x+y)) : P x :=
  DirectSum.induction_on x z g a

theorem ext {U : Type u} [AddCommGroup U] [Module k U]
    {f g : Total A →ₗ[k] U} (h : ∀ i x, f (put A i x) = g (put A i x)) : f = g :=
  by
    apply DirectSum.linearMap_ext
    intro i
    exact LinearMap.ext (h i)

def W (i : ℤ) : Submodule k (Total A) := LinearMap.range (put A i)

def extract : Total A →ₗ[k] DirectSum ℤ (fun i => W A i) :=
  fold A (fun i => (DirectSum.lof k ℤ (fun i => W A i) i).comp (put A i).rangeRestrict)

theorem extract_put (i : ℤ) (x : A.c.X i) :
    extract A (put A i x) = DirectSum.of (fun i => W A i) i ((put A i).rangeRestrict x) :=
  fold_put A _ _ _

theorem extract_cancel :
    (DirectSum.coeLinearMap (W A)).comp (extract A) = LinearMap.id := by
  apply ext A
  intro i x
  rw [LinearMap.comp_apply,extract_put,DirectSum.coeLinearMap_of]
  rfl

theorem extract_inverse :
    (extract A).comp (DirectSum.coeLinearMap (W A)) = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  rintro ⟨x,h⟩
  obtain ⟨x,rfl⟩ := h
  simp only [LinearMap.comp_apply,LinearMap.id_apply,DirectSum.lof_eq_of,
    DirectSum.coeLinearMap_of]
  exact extract_put A i x

theorem grading : DirectSum.IsInternal (W A) := by
  change Function.Bijective (DirectSum.coeLinearMap (W A))
  refine ⟨Function.LeftInverse.injective (g:=extract A) ?_,
    Function.RightInverse.surjective (g:=extract A) ?_⟩
  · intro x; exact LinearMap.congr_fun (extract_inverse A) x
  · intro x; exact LinearMap.congr_fun (extract_cancel A) x

#print axioms grading

end HigherReconstruction.PointRecovery.Morita.Assemble
