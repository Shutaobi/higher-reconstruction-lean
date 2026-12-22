import HigherReconstruction.HR67OriginalStableSurvivingScalarKernel
import HigherReconstruction.GZAdicQuotient
import HigherReconstruction.JJRadical

/-! The image of the original End radical is the actual stable
quotient's Jacobson radical. The two inclusions use the actual
Corner.read and the already descended surviving character. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual.GZ.AdicRadical
open scoped Classical
variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [IsLocalRing R]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}

local notation "Λ" => Module.End R (R × M)
local notation "A₀" => (HigherReconstruction.FiniteQuotient.Corner.A (Standard.C R M) k)
local notation "q₀" => (HigherReconstruction.FiniteQuotient.Corner.read (Standard.C R M) k)

theorem originalEndRead_radical_image_eq_stable_radical
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a) :
    Ideal.map (AlgHom.toRingHom q₀) (radical Λ) = radical A₀ := by
  let q : Λ →+* A₀ := AlgHom.toRingHom q₀
  let χ : A₀ →ₐ[k] k := originalStableSurvivingScalar D
  change Ideal.map q (radical Λ) = radical A₀
  have hq : Function.Surjective q := ((Standard.C R M).laws k).onto
  apply le_antisymm (map_radical q hq)
  intro z hz
  have hker : RingHom.ker (AlgHom.toRingHom χ) = Ideal.map q (radical Λ) :=
    originalStableSurvivingScalar_ker_eq_read_radical D
  let p : A₀ →ₐ[k] (Unit → k) := (Algebra.ofId k (Unit → k)).comp χ
  let val : (Unit → k) →ₐ[k] k := Pi.evalAlgHom k (fun _ : Unit => k) ()
  have hp : p z = 0 :=
    HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks.radical_killed p hz
  have hval : val (p z) = χ z := val.commutes (χ z)
  have hχ : χ z = 0 := hval.symm.trans ((congrArg val hp).trans (map_zero val))
  rw [← hker]
  exact RingHom.mem_ker.mpr hχ

#print axioms originalEndRead_radical_image_eq_stable_radical
end HigherReconstruction.FiniteQuotient.Recognition
