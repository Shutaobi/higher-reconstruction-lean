import HigherReconstruction.JHInput
import Mathlib.RingTheory.KrullDimension.Basic

/-! The project's literal prime-flag certificate gives the Mathlib
Krull dimension of the same R. Its one-curve consumer uses the
original hypersurface and depth witness, not the IW223 syzygy input,
a replacement ring, or an asserted Gorenstein/CY conclusion. -/
noncomputable section

namespace HigherReconstruction.PrimeGrowth
open Order
universe u
variable {R : Type u} [CommRing R]

theorem three_ringKrullDim (h : Three R) : ringKrullDim R = 3 := by
  change Order.krullDim (PrimeSpectrum R) = 3
  apply le_antisymm
  · rw [Order.krullDim, iSup_le_iff]
    intro p
    have hp : p.length ≤ 3 := by
      by_contra! hlong
      let i₀ : Fin (p.length + 1) := ⟨0, by omega⟩
      let i₁ : Fin (p.length + 1) := ⟨1, by omega⟩
      let i₂ : Fin (p.length + 1) := ⟨2, by omega⟩
      let i₃ : Fin (p.length + 1) := ⟨3, by omega⟩
      let i₄ : Fin (p.length + 1) := ⟨4, by omega⟩
      have hi₀ : i₀ < i₁ := by change (0 : ℕ) < 1; decide
      have hi₁ : i₁ < i₂ := by change (1 : ℕ) < 2; decide
      have hi₂ : i₂ < i₃ := by change (2 : ℕ) < 3; decide
      have hi₃ : i₃ < i₄ := by change (3 : ℕ) < 4; decide
      exact h.2 (p i₀).asIdeal (p i₁).asIdeal (p i₂).asIdeal (p i₃).asIdeal (p i₄).asIdeal
        (p i₀).isPrime (p i₁).isPrime (p i₂).isPrime (p i₃).isPrime (p i₄).isPrime
        ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr (p.strictMono hi₀))
        ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr (p.strictMono hi₁))
        ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr (p.strictMono hi₂))
        ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr (p.strictMono hi₃))
    exact Nat.cast_le.mpr hp
  · obtain ⟨a,b,c,d,ha,hb,hc,hd,hab,hbc,hcd⟩ := h.1
    let a' : PrimeSpectrum R := ⟨a,ha⟩
    let b' : PrimeSpectrum R := ⟨b,hb⟩
    let c' : PrimeSpectrum R := ⟨c,hc⟩
    let d' : PrimeSpectrum R := ⟨d,hd⟩
    let p : LTSeries (PrimeSpectrum R) :=
      ⟨3, ![a',b',c',d'], by
        intro j
        fin_cases j
        · exact (PrimeSpectrum.asIdeal_lt_asIdeal a' b').mp hab
        · exact (PrimeSpectrum.asIdeal_lt_asIdeal b' c').mp hbc
        · exact (PrimeSpectrum.asIdeal_lt_asIdeal c' d').mp hcd⟩
    exact (Order.le_krullDim_iff (n:=3)).mpr ⟨p,rfl⟩

#print axioms three_ringKrullDim
end HigherReconstruction.PrimeGrowth

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
open FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart

variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [Fintype I] [IsLocalRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] {E : Equation k I R}

theorem Evidence.actualRingKrullDim (X : Evidence E M) : ringKrullDim R = 3 := by
  letI := noetherian E
  let T := X.input
  letI : CommRing T.S := T.ring
  letI : IsLocalRing T.S := T.localRing
  letI : IsNoetherianRing T.S := T.noetherian
  letI : IsDomain T.S := T.domain
  letI : Algebra T.S R := T.quotient
  exact PrimeGrowth.three_ringKrullDim (LowPrime.dimension T.sys T.eqn T.push.mcmEnd)

#print axioms Evidence.actualRingKrullDim
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
end
