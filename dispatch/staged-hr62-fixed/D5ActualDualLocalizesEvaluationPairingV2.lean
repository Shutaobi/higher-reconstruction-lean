import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.LinearAlgebra.Dual.Defs

/-! Transposition on the two specified localized modules respects the
same actual evaluation. The argument first tests on old T-generators,
then on old dual-bundle generators. Both multiplicative sets are
allowed to be the genuine ones on their respective module faces. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u
variable {R A M N M' N' : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
variable [AddCommGroup M'] [AddCommGroup N'] [Module A M'] [Module A N']
variable [Module R M'] [Module R N'] [IsScalarTower R A M'] [IsScalarTower R A N']

private theorem actualLocalizedEvaluationScalar_isUnit (s : R) (h : IsUnit (algebraMap R A s)) :
    IsUnit (algebraMap R (Module.End R A) s) := by
  apply (Module.End.isUnit_iff _).mpr
  have hA : Function.Bijective (fun x : A => algebraMap R A s • x) := h.smul_bijective
  simpa only [Module.algebraMap_end_apply, algebraMap_smul] using hA

theorem actualTransposeEvaluation_of_localizedFaces
    (S_M S_N : Submonoid R) (lM : M →ₗ[R] M') (lN : N →ₗ[R] N')
    [IsLocalizedModule S_M lM] [IsLocalizedModule S_N lN]
    (um : ∀ s : S_M, IsUnit (algebraMap R A (s : R)))
    (un : ∀ s : S_N, IsUnit (algebraMap R A (s : R)))
    (e : N →ₗ[R] Module.Dual R M) (e' : N' →ₗ[A] Module.Dual A M')
    (f : Module.End R M) (f' : Module.End A M')
    (g : Module.End R N) (g' : Module.End A N')
    (hM : ∀ x, lM (f x) = f' (lM x)) (hN : ∀ n, lN (g n) = g' (lN n))
    (hE : ∀ n x, e' (lN n) (lM x) = algebraMap R A (e n x))
    (hTranspose : ∀ n x, e (g n) x = e n (f x))
    (n' : N') (x' : M') : e' (g' n') x' = e' n' (f' x') := by
  have hgen (n : N) (x : M) : e' (g' (lN n)) (lM x) = e' (lN n) (f' (lM x)) := by
    rw [← hN n, hE (g n) x, hTranspose n x, ← hE n (f x), hM x]
  have row (n : N) (x : M') : e' (g' (lN n)) x = e' (lN n) (f' x) := by
    let u : M' →ₗ[R] A := (e' (g' (lN n))).restrictScalars R
    let v : M' →ₗ[R] A := ((e' (lN n)).comp f').restrictScalars R
    have h : u = v := IsLocalizedModule.ext S_M lM
      (fun s => actualLocalizedEvaluationScalar_isUnit (s : R) (um s)) (LinearMap.ext (hgen n))
    exact LinearMap.congr_fun h x
  let u : N' →ₗ[R] A := ((Module.Dual.eval A M' x').comp (e'.comp g')).restrictScalars R
  let v : N' →ₗ[R] A := ((Module.Dual.eval A M' (f' x')).comp e').restrictScalars R
  have h : u = v := IsLocalizedModule.ext S_N lN
    (fun s => actualLocalizedEvaluationScalar_isUnit (s : R) (un s))
    (LinearMap.ext (fun n => row n x'))
  exact LinearMap.congr_fun h n'

#print axioms actualTransposeEvaluation_of_localizedFaces
end HigherReconstruction.D5ActualAffine
end
