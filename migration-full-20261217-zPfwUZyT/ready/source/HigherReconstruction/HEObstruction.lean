import HigherReconstruction.HEPower

/-!
# The obstruction cokernel has no simultaneous parameter-power torsion
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
open FiniteQuotient FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open IsLocalRing
universe u
variable {R M N A B : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
set_option maxHeartbeats 1700000



open Cech.Time
variable {x y : R} {u : A →ₗ[R] B}

theorem detorsion (a : Pair x y A) (b : Cech.Time.Regular x B) (inj : Function.Injective u)
    (z : B) (hx : x • z ∈ LinearMap.range u) (hy : y • z ∈ LinearMap.range u) :
    z ∈ LinearMap.range u := by
  obtain ⟨r,hr⟩ := hx
  obtain ⟨s,hs⟩ := hy
  have cross : y • r = x • s := inj (by rw [map_smul,map_smul,hr,hs,smul_comm])
  obtain ⟨v,hv⟩ := a.second _ _ cross
  exact ⟨v,b (by change x • u v = x • z;rw [←map_smul,hv,hr])⟩

/-- This is not a claim that the whole obstruction module is regular.
It is the exclusion of simultaneous x- and y-power torsion. -/
theorem no_obstruction (a : Pair x y A) (b : Cech.Time.Regular x B)
    (inj : Function.Injective u) (m n : ℕ) (z : B ⧸ LinearMap.range u)
    (hx : x^m • z=0) (hy : y^n • z=0) : z=0 := by
  obtain ⟨w,rfl⟩ := (LinearMap.range u).mkQ_surjective z
  rw [←map_smul] at hx hy
  exact (Submodule.Quotient.mk_eq_zero _).mpr (detorsion (a.powers m n) (increase b m)
    inj w ((Submodule.Quotient.mk_eq_zero _).mp hx) ((Submodule.Quotient.mk_eq_zero _).mp hy))

#print axioms detorsion
#print axioms no_obstruction

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift

