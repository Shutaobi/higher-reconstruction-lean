import HigherReconstruction.D5GeoPrimeChains
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# External commutative-algebra inputs: precise scopes

All prime flags are in the ambient ring and start above I, hence
measure height in its quotient, not the ambient embedding dimension.
We write local membership by clearing a denominator outside p.
This keeps Serre's theorem, the regular local parameter theorem,
the complete-intersection depth theorem, and Krull's height theorem
as distinct external results; none is specialized to the D₅ equation.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

open GenericDoubleRoot
variable {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L]

namespace Height
variable {U : Type*} [CommRing U]

/-- Membership of g/1 in I Uₚ. -/
def At (p I : Ideal U) (g : U) : Prop := ∃ s : U, s ∉ p ∧ s*g ∈ I

/-- Multiplication by a/1 is injective modulo I Uₚ. -/
def LocalNZ (p I : Ideal U) (a : U) : Prop :=
  ∀ g : U, At p I (a*g) → At p I g

/-- Serre S₂ for U/I; the nonempty and two-step prime flags
are exactly the local dimension lower bounds 1 and 2. -/
def S2 (I : Ideal U) : Prop :=
  ∀ p : Ideal U, p.IsPrime → I ≤ p →
    (One I p → ∃ a ∈ p, LocalNZ p I a) ∧
    (Two I p → ∃ a ∈ p, ∃ b ∈ p, LocalNZ p I a ∧ LocalNZ p (addOne I a) b)

/-- Regularity in local dimension zero or one: the maximal ideal
vanishes in the field case, and is principal in the DVR case. -/
def LowRegular (I p : Ideal U) : Prop :=
  (¬One I p → ∀ g ∈ p, At p I g) ∧
  (One I p → ∃ a ∈ p, ∀ g ∈ p, At p (addOne I a) g)

def R1 (I : Ideal U) : Prop :=
  ∀ p : Ideal U, p.IsPrime → I ≤ p → ¬Two I p → LowRegular I p

/-- An actual domain integrally closed in its own fraction field.
A total fraction ring is available already before proving the domain condition. -/
def Normal (T : Type*) [CommRing T] : Prop :=
  IsDomain T ∧ ∀ (z : FractionRing T) (F : Polynomial T), F.Monic →
    F.eval₂ (algebraMap T (FractionRing T)) z = 0 →
    ∃ a : T, algebraMap T (FractionRing T) a = z

/-- Serre's normality criterion, forward implication to normality,
for nonzero quotients of a Noetherian local ring. -/
def Serre (T : Type*) [CommRing T] : Prop :=
  IsNoetherianRing T → IsLocalRing T →
  ∀ I : Ideal T, I ≠ ⊤ → R1 I → S2 I → Normal (T ⧸ I)

/-- Krull's height theorem in the two-generator case, applied in U/I.
No conclusion is assumed unless p is the radical itself. -/
def TwoGeneratorBound (T : Type*) [CommRing T] : Prop :=
  IsNoetherianRing T → ∀ (I p : Ideal T) (a b : T), p.IsPrime →
    (addOne (addOne I a) b).radical = p → ¬Three I p

/-- A quotient of a regular local ring by a regular element is
Cohen–Macaulay, hence S₂. Here the regular ring is a formal disk. -/
def HypersurfaceCM (F : Type*) [Field F] : Prop :=
  ∀ f : S F, f ≠ 0 → ¬ IsUnit f → S2 (Ideal.span {f})

/-- The quotient of the localized formal disk by a member of a
regular system of parameters is regular. Only the height ≤1 cases
of that standard result for the quotient are used. -/
def RegularParameter (F : Type*) [Field F] : Prop :=
  ∀ (p : Ideal (S F)) (f : S F), p.IsPrime → f ∈ p →
    ¬At p (p^2) f → ¬Two (Ideal.span {f}) p → LowRegular (Ideal.span {f}) p

theorem local_nz_of_nz {I : Ideal U} {a : U} (h : NZ I a) (p : Ideal U) :
    LocalNZ p I a := by
  rintro g ⟨s,hs,e⟩
  rw [mul_left_comm] at e
  exact ⟨s,hs,h _ e⟩

end Height

end HigherReconstruction.D5Contact.Formal.Geometry
