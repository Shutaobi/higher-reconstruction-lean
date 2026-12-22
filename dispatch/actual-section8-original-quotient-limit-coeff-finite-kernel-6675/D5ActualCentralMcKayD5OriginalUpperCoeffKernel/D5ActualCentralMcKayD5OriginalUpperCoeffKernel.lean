import D5ActualCentralMcKayD5OriginalUpperRead
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! The original substitution has a finite coefficient kernel at
each upper address. Finiteness is tested on the actual lower series
whose every coefficient is 1, so the support does not depend on the
series to which the substitution will be applied. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
universe u
variable (K : Type u) [Field K]

theorem originalD5McKayUpperVar_exactHasSubst (i : K) :
    MvPowerSeries.HasSubst (originalD5McKayUpperVar K i) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro j
  cases j with
  | x => simp [originalD5McKayUpperVar, invariantX]
  | u => simp [originalD5McKayUpperVar, invariantZ]
  | z => simp [originalD5McKayUpperVar, invariantY]

def originalD5McKayUpperCoeffKernel (i : K) (e : Bool →₀ ℕ) (d : Chart.Axis →₀ ℕ) : K :=
  MvPowerSeries.coeff (R := K) e
    (d.prod fun j n => originalD5McKayUpperVar K i j ^ n)

theorem originalD5McKayUpperAmbient_coeff_finsum (i : K) (g : Chart.Ring3 K) (e : Bool →₀ ℕ) :
    MvPowerSeries.coeff (R := K) e (originalD5McKayUpperAmbient K i g) =
      finsum (fun d : Chart.Axis →₀ ℕ =>
        MvPowerSeries.coeff (R := K) d g • originalD5McKayUpperCoeffKernel K i e d) := by
  rw [originalD5McKayUpperAmbient, MvPowerSeries.substAlgHom_apply]
  exact MvPowerSeries.coeff_subst (originalD5McKayUpperVar_exactHasSubst K i) g e

theorem originalD5McKayUpperCoeffKernel_finite (i : K) (e : Bool →₀ ℕ) :
    Set.Finite (Function.support (originalD5McKayUpperCoeffKernel K i e)) := by
  let a : Chart.Ring3 K := fun _ : Chart.Axis →₀ ℕ => 1
  have h : Set.Finite (Function.support (fun d : Chart.Axis →₀ ℕ =>
      MvPowerSeries.coeff (R := K) d a • originalD5McKayUpperCoeffKernel K i e d)) :=
    MvPowerSeries.coeff_subst_finite (originalD5McKayUpperVar_exactHasSubst K i) a e
  have hfun : (fun d : Chart.Axis →₀ ℕ =>
      MvPowerSeries.coeff (R := K) d a • originalD5McKayUpperCoeffKernel K i e d) =
        originalD5McKayUpperCoeffKernel K i e := by
    funext d
    change (1 : K) • originalD5McKayUpperCoeffKernel K i e d =
      originalD5McKayUpperCoeffKernel K i e d
    exact one_smul K _
  exact hfun ▸ h

#print axioms originalD5McKayUpperVar_exactHasSubst
#print axioms originalD5McKayUpperAmbient_coeff_finsum
#print axioms originalD5McKayUpperCoeffKernel_finite
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
