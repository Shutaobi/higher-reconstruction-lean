import HigherReconstruction.JAStable
import Mathlib.RingTheory.Localization.Integer

/-!
# §7.4 degree-zero descent for a finite algebra of birational sections
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime
open D5Contact.Formal.Geometry.Height IsLocalRing
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 460000
set_option maxRecDepth 3800

namespace Sections
variable [IsDomain R] {A : Type u} [CommRing A] [Algebra R A] [Module.Finite R A]
local notation "ι" => algebraMap R (FractionRing R)

/-- Finiteness of the structure-sheaf sections gives a *uniform*
denominator, even before using the generic-point map's injectivity. -/
theorem common (e : A →ₐ[R] FractionRing R) :
    ∃ a : R, a ≠ 0 ∧ ∀ x : A, ∃ r : R, ι r = ι a * e x := by
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R:=R) (M:=A)
  obtain ⟨a,h⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) s e
  refine ⟨a,nonZeroDivisors.ne_zero a.property,?_⟩
  intro x
  have hx : x ∈ Submodule.span R (s : Set A) := by rw [hs];trivial
  rw [← Algebra.smul_def]
  change IsLocalization.IsInteger R ((a:R) • e x)
  refine Submodule.span_induction
    (p:=fun z _ => IsLocalization.IsInteger R ((a:R) • e z)) h ?_ ?_ ?_ hx
  · change IsLocalization.IsInteger R ((a:R) • e 0)
    rw [map_zero,smul_zero];exact IsLocalization.isInteger_zero
  · intro y z _ _ p q
    rw [map_add,smul_add]
    exact IsLocalization.isInteger_add p q
  · intro r y _ p
    rw [map_smul,smul_comm]
    exact IsLocalization.isInteger_smul p

/-- Properness enters through finite sections, and birationality through
the injective restriction into the generic stalk. Integrally closedness
gives surjectivity of the actual scalar map R → Γ(X,𝒪), not an abstract
isomorphism of the two rings. -/
theorem global [IsNoetherianRing R] (H : Normal R) (e : A →ₐ[R] FractionRing R)
    (inj : Function.Injective e) : Function.Bijective (algebraMap R A) := by
  obtain ⟨a,nz,d⟩ := common e
  constructor
  · intro x y h
    exact IsFractionRing.injective R (FractionRing R)
      ((e.commutes x).symm.trans ((congrArg e h).trans (e.commutes y)))
  · intro x
    obtain ⟨f,monic,root⟩ := power_integral a nz (e x) (fun n => by
      obtain ⟨r,hr⟩ := d (x^n)
      exact ⟨r,by rwa [map_pow] at hr⟩)
    obtain ⟨r,hr⟩ := H.2 (e x) f monic root
    exact ⟨r,inj ((e.commutes r).trans hr)⟩

#print axioms common
#print axioms global
end Sections
end HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime

