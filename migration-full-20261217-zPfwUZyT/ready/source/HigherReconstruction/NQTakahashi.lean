import HigherReconstruction.NQDepth
import HigherReconstruction.HHPeriodGenerator

/-!
# From Takahashi 6.6 to a single pair on the stable CM category

Objects include the zero module separately. A thick *subcategory*
is nonempty. Cat.Thick only gives two closure conditions, hence the
occupancy guard in each application of the named correspondence.
Support is computed directly from localized freeness.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak
open Characteristic.K.HExt.Polar Periodic FiniteQuotient FiniteQuotient.Recognition.Periodic
set_option maxRecDepth 5300
set_option maxHeartbeats 1200000

abbrev CM (R : Type) [CommRing R] [IsLocalRing R] :=
  {U : BRTV.Coh R // Subsingleton U.M ∨ Depth.AtLeast R U.M 3}

variable {R : Type} [CommRing R] [IsLocalRing R]

def nf (U : CM R) : Set (Ideal R) := Support.nonfree R U.val.M

theorem zero_iff_free (T A : Type) [CommRing T] [IsLocalRing T]
    [AddCommGroup A] [Module T A] [Module.Finite T A] :
    (1 : Stable T A) = 0 ↔ Module.Free T A := by
  rw [← map_one (Ideal.Quotient.mk (freeIdeal T A)),stable_zero]
  constructor
  · rintro ⟨F,_,_,_,_,i,p,h⟩
    have e : p.comp i = LinearMap.id := LinearMap.ext h
    letI := Module.Projective.of_split i p e
    exact Support.local_free
  · intro h
    exact ⟨A,inferInstance,inferInstance,h,inferInstance,LinearMap.id,LinearMap.id,
      fun _ => rfl⟩

/-- Support in the sense of Takahashi Def. 6.3: the identity is
nonzero in the localized stable category. -/
def stableAt (U : CM R) : Set (Ideal R) :=
  {p | ∃ hp : p.IsPrime, (1 : Stable (Localization (@Ideal.primeCompl R _ p hp))
    (LocalizedModule (@Ideal.primeCompl R _ p hp) U.val.M)) ≠ 0}

theorem support_eq (U : CM R) : stableAt U = nf U := by
  ext p
  constructor
  · rintro ⟨hp,z⟩
    letI := hp
    letI := Support.local_at p
    letI := (Support.cover R U.val.M).loc_finite p.primeCompl
    exact ⟨hp,fun h => z ((zero_iff_free (Localization p.primeCompl)
      (LocalizedModule p.primeCompl U.val.M)).mpr h)⟩
  · rintro ⟨hp,z⟩
    letI := hp
    letI := Support.local_at p
    letI := (Support.cover R U.val.M).loc_finite p.primeCompl
    exact ⟨hp,fun h => z ((zero_iff_free (Localization p.primeCompl)
      (LocalizedModule p.primeCompl U.val.M)).mp h)⟩

def supp (P : CM R → Prop) : Set (Ideal R) :=
  {q | ∃ U : CM R, P U ∧ q ∈ stableAt U}

def inv (Z : Set (Ideal R)) (U : CM R) : Prop := stableAt U ⊆ Z

def ClosedUnder (Z : Set (Ideal R)) : Prop :=
  ∀ p ∈ Z, ∀ q : Ideal R, q.IsPrime → p ≤ q → q ∈ Z

theorem upwards [IsNoetherianRing R] (U : CM R) : ClosedUnder (stableAt U) := by
  rw [support_eq,nf,← Support.stable_locus (Support.cover R U.val.M)]
  intro p hp q hq h
  exact ⟨hq,hp.2.trans h⟩

variable [IsDomain R] [IsNoetherianRing R]

/-- The cited classification restricted to an actual stable CM presentation.
No assertion that the correspondence holds in an arbitrary graded category. -/
structure Theorem66 (C : Cat.{0} (CM R)) : Prop where
  image : ∀ P, C.Thick P → (∃ X, P X) →
    ClosedUnder (supp P) ∧ supp P ⊆ singularPrimes R
  inverse : ∀ Z, ClosedUnder Z → Z ⊆ singularPrimes R →
    C.Thick (inv Z) ∧ (∃ X, inv Z X)
  fromSupport : ∀ P, C.Thick P → (∃ X, P X) → inv (supp P) = P
  fromThick : ∀ Z, ClosedUnder Z → Z ⊆ singularPrimes R → supp (inv Z) = Z

namespace Theorem66
variable {C : Cat.{0} (CM R)} (t : Theorem66 C)

include t in
theorem singular (U : CM R) : stableAt U ⊆ singularPrimes R := by
  have top : C.Thick (fun _ => True) := by
    constructor <;> intros <;> trivial
  intro q hq
  exact (t.image _ top ⟨U,trivial⟩).2 ⟨U,trivial,hq⟩

include t in
theorem two (U V : CM R) : C.thickOf U V ↔ nf V ⊆ nf U := by
  rw [← support_eq,← support_eq]
  constructor
  · intro h
    exact h _ (t.inverse (stableAt U) (upwards U) (t.singular U)).1 (fun _ z => z)
  · intro sub P closed hu
    rw [← t.fromSupport P closed ⟨U,hu⟩]
    exact fun q h => ⟨U,hu,sub h⟩

end Theorem66
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.CM
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.nf
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.zero_iff_free
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.stableAt
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.support_eq
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.supp
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.inv
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.ClosedUnder
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.upwards
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.Theorem66
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.Theorem66.singular
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Tak.Theorem66.two
