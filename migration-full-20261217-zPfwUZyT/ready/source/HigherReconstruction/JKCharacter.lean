import HigherReconstruction.JJCharacter
import HigherReconstruction.SCBrown

/-!
# §7.4 the four literal Brown–Wemyss algebras have one intrinsic character
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks
open FiniteQuotient FiniteQuotient.Standard IsLocalRing
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 85000
variable {R M : Type} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
local notation "Λ" => Module.End R (R × M)
local notation "𝔪" => maximalIdeal R
local notation "ϵ" => ((1:R),(0:M))

open HigherReconstruction.PCDual.GZ HigherReconstruction.Moser
open Jacobi Jacobi.Single Jacobi.Chain Jacobi.Weights
variable {k B J : Type} [Field k] [Ring B] [Algebra k B]

def jacCharacter [Fintype J] {W : Series k J} (h : Normal (bouquet J) W) :
    Character k (JacRing W) := ⟨aug h, jac_unit h⟩

/-- This step uses neither Chevalley nor the Nullstellensatz, and takes
the Brown–Wemyss list *before* the cubic normalization. For the
quadratic form, reduction to one loop is essential. -/
theorem listed_character [CharZero k] (h : Listed k B) : Nonempty (Character k B) := by
  unfold Listed at h
  rcases h with ⟨m,hm,⟨φ⟩⟩ | h₁ | h₂ | h₃
  · obtain ⟨hr,e⟩ := odd_reindex k m hm
    rw [e] at φ
    exact ⟨(jacCharacter (odd_weighted k hr).1).along φ⟩
  · obtain ⟨φ⟩ := h₁
    exact ⟨(jacCharacter (plain_weighted k).1).along φ⟩
  · obtain ⟨φ⟩ := h₂
    have h : Normal (bouquet A) (bare (rawCubic k)) := by
      apply (minimal_iff _).mpr
      exact (van_mono k (u:=[x,x,x]) (n:=3) (by decide)).add
        (van_mono k (u:=[x,y,y,y]) (by decide))
    exact ⟨(jacCharacter h).along φ⟩
  · obtain ⟨φ⟩ := h₃
    exact ⟨(jacCharacter (zero_normal k Unit)).along
      ((φ.trans (square_line k)).trans (zeroQuotient k Unit))⟩

#print axioms jacCharacter
#print axioms listed_character
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks

