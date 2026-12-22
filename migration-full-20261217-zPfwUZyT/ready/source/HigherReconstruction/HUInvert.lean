import HigherReconstruction.FLMap
import HigherReconstruction.D5GeoCoordinates
import HigherReconstruction.D5GeoDrop

/-!
# Strict jet maps remain strict across localization at the transverse prime
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.GenericChart
open IsLocalRing Singular V Section Chart GenericDoubleRoot
open FiniteQuotient.Recognition.Periodic.Series
open scoped Classical
open MvPowerSeries (X C coeff constantCoeff)
universe u
variable {K : Type u} [Field K] (c : K)
local notation "𝕋" => (X t : S K)
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 4800
set_option maxHeartbeats 1500000



open Height.Prime
open FiniteQuotient.Recognition.Periodic
variable {A B : Type u} [CommRing A] [CommRing B] (q : Ideal A) [q.IsPrime]
   (J : Ideal B) (f : A →+* B) (units : ∀ s : q.primeCompl, IsUnit (f s))
   (strict : ∀ n : ℕ, ∀ x, f x ∈ J^n ↔ x ∈ q^n)

theorem represent (x : loc q) :
    ∃ (s : q.primeCompl) (a : A), into q s * x = into q a := by
  obtain ⟨⟨a,s⟩,h⟩ := IsLocalizedModule.surj q.primeCompl (Algebra.linearMap A (loc q)) x
  exact ⟨s,a,by rw [into,←Algebra.smul_def];exact h⟩

theorem cancel_unit (I : Ideal A) {x y : A} (u : IsUnit x) :
    x * y ∈ I ↔ y ∈ I := by
  refine ⟨fun h => ?_,fun h => I.mul_mem_left x h⟩
  obtain ⟨a,ha⟩ := u.exists_left_inv
  have hz := I.mul_mem_left a h
  rwa [←mul_assoc,ha,one_mul] at hz

include strict in
theorem strict_lift (n : ℕ) (x : loc q) :
    (IsLocalization.lift units : loc q →+* B) x ∈ J^n ↔ x ∈ (q.map (into q))^n := by
  let g : loc q →+* B := IsLocalization.lift units
  have hg : ∀ a, g (into q a) = f a := IsLocalization.lift_eq units
  rw [←Ideal.map_pow]
  constructor
  · intro h
    obtain ⟨s,a,e⟩ := represent q x
    have hf : f a ∈ J^n := by
      rw [←hg,←e,map_mul]
      exact Ideal.mul_mem_left _ _ h
    apply (cancel_unit _ (IsLocalization.map_units (loc q) s)).mp
    rw [show algebraMap A (loc q) s = into q s from rfl,e]
    exact Ideal.mem_map_of_mem _ ((strict n a).mp hf)
  · have h : (q^n).map (into q) ≤ (J^n).comap g := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change g (into q a) ∈ J^n
      rw [hg]
      exact (strict n _).mpr ha
    exact fun hy => h hy

#print axioms represent
#print axioms strict_lift

end HigherReconstruction.D5Contact.Formal.Geometry.GenericChart

