import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Ring

/- Uncompiled. Elementary denominator core of the Ext-colimit / principal local
cohomology comparison. No nonzerodivisor or flatness assumption. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt
universe u v
variable {Z : Type u} [CommRing Z] {B : Type v} [AddCommGroup B] [Module Z B]

/-- Multiplication by the denominator. Its image is the principal ideal. -/
abbrev den (t : Z) (i : ℕ) : Z →ₗ[Z] Z := LinearMap.mulLeft Z (t ^ i)

private def denKers (t : Z) : ℕ →o Submodule Z Z where
  toFun i := (LinearMap.ker (den t i))
  monotone' := by
    intro i j hij z hz
    change t ^ i * z = 0 at hz
    change t ^ j * z = 0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    calc
      t ^ (i+k) * z = t^k * (t^i * z) := by rw [pow_add]; ring
      _ = 0 := by rw [hz, mul_zero]

/-- A single exponent works simultaneously for every denominator, every
possibly torsion coefficient module and every numerator. -/
theorem uniformAnnihilatorShift51 [IsNoetherianRing Z] (t : Z) :
    ∃ r : ℕ, ∀ n : ℕ, ∀ a : Z, t^(r+n) * a = 0 → t^r * a = 0 := by
  obtain ⟨r,h⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian Z Z) (denKers t)
  refine ⟨r,fun n a ha => ?_⟩
  have H : a ∈ denKers t (r+n) := by
    change t^(r+n) * a = 0
    exact ha
  rw [← h (r+n) (Nat.le_add_right r n)] at H
  change t^r * a = 0 at H
  exact H

private def evalNumerator (x : B) : Z →ₗ[Z] B where
  toFun z := z • x
  map_add' z w := add_smul z w x
  map_smul' z w := mul_smul z w x

/-- The ACTUAL hom on the principal syzygy which evaluates at the chosen
numerator. No freeness of the principal ideal is used. -/
def numeratorHom51 (t : Z) (i : ℕ) (x : B)
    (hx : ∀ a : Z, t^i*a = 0 → a • x = 0) :
    (LinearMap.range (den t i)) →ₗ[Z] B :=
  (((LinearMap.ker (den t i))).liftQ (evalNumerator x) (fun a ha => hx a ha)).comp
    (LinearMap.quotKerEquivRange (den t i)).symm.toLinearMap

theorem numeratorHomOnMultiples51 (t : Z) (i : ℕ) (x : B)
    (hx : ∀ a : Z, t^i*a = 0 → a • x = 0) (a : Z) :
    numeratorHom51 t i x hx ((LinearMap.rangeRestrict (den t i)) a) = a • x := by
  change (LinearMap.ker (den t i)).liftQ (evalNumerator x)
    (fun z hz => hx z hz)
    ((LinearMap.quotKerEquivRange (den t i)).symm
      ⟨(den t i) a, ⟨a, rfl⟩⟩) = a • x
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

/-- Every initial x/t^n is represented after shift by an honest homomorphism
(t^(r+n))→B with value t^r*x on the generator, even if t or x is torsion.
This produces the principal-syzygy representative of the extension class. -/
theorem everyFractionHasSyzygyLift51 [IsNoetherianRing Z] (t : Z) :
    ∃ r : ℕ, ∀ (n : ℕ) (x : B), ∃ L : (LinearMap.range (den t (r+n))) →ₗ[Z] B,
    ∀ a : Z, L ((LinearMap.rangeRestrict (den t (r+n))) a) = a • (t^r • x) := by
  obtain ⟨r,hr⟩ := uniformAnnihilatorShift51 t
  refine ⟨r,fun n x => ?_⟩
  have h (a : Z) (ha : t^(r+n) * a = 0) : a • (t^r • x) = 0 := by
    rw [← mul_smul, mul_comm a, hr n a ha, zero_smul]
  exact ⟨numeratorHom51 t (r+n) (t^r • x) h,
    numeratorHomOnMultiples51 t (r+n) _ h⟩

#print axioms everyFractionHasSyzygyLift51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt
end
