import HigherReconstruction.JEAugment
import HigherReconstruction.JFClosed

/-!
# §7.4 Čech data and explicit external assumptions on the same one-curve pushforward
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]
local notation "Γ" => Module.End R (R × M)
local notation "V" => R × M
local notation "Vᵛ" => Module.Dual R (R × M)



namespace OneCurve

/-- Affine Čech inputs for one specific contraction. These are the linear
data extracted from the chosen cover, **not** a definition of a scheme or
of projectivity. Finiteness of A is the proper-mapping input; e is
restriction to the birational generic point. X includes gluing and a
commuting trivialization of the canonical Čech complex by crepancy. -/
structure Sections (R : Type u) [CommRing R] [IsDomain R] where
  A : Type u
  [ring : CommRing A]
  [algebra : Algebra R A]
  finite : Module.Finite R A
  e : A →ₐ[R] FractionRing R
  inject : Function.Injective e
  E : Type u
  W : Type u
  F : ℕ → Type u
  G : ℕ → Type u
  [ae : AddCommGroup E]
  [aw : AddCommGroup W]
  [af : ∀ n, AddCommGroup (F n)]
  [ag : ∀ n, AddCommGroup (G n)]
  [me : Module R E]
  [mw : Module R W]
  [mf : ∀ n, Module R (F n)]
  [mg : ∀ n, Module R (G n)]
  X : LowPrime.Sections.Cover R A E W F G

namespace Sections
attribute [local instance] ring algebra ae aw af ag me mw mf mg
variable (T : Sections R)

/-- External Murayama A(i)(a), Δ=D=0, in the chosen Čech coordinates.
Regularity of the source, the dualizing complex over the complete base
and bigness on the generic point enter in proving this premise. -/
def Murayama : Prop := T.X.vanishing

/-- Van den Bergh A/B and 3.2.10–11 specialized to the same marked
pushforward and unit augmentation. This is required only for the
actual projective crepant map, with fibre dimension at most one and one
reduced exceptional P¹. No such implication is asserted for a random
tuple of complexes. -/
def VdB (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  T.X.resolves → Push R M

omit [IsLocalRing R] in
theorem augmentation (H : Height.Normal R) (m : T.Murayama) :
    Cech.Augmented T.X.unitSection T.X.d₀ T.X.d := by
  letI := T.finite
  exact T.X.unit_augmentation H T.e T.inject m

theorem push (H : Height.Normal R) (m : T.Murayama) (v : T.VdB M) : Push R M :=
  v (T.augmentation H m)

#print axioms Murayama
#print axioms VdB
#print axioms augmentation
#print axioms push
end Sections
end OneCurve
end HigherReconstruction.PeifferBar.Adjoined.Modifying

