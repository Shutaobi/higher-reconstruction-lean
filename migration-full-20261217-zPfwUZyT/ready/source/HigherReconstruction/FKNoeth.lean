import HigherReconstruction.FKFlatten

/-!
# Noetherianity of actual finite-variable formal series by coordinate splitting
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Series
open IsLocalRing MvPowerSeries
open scoped Classical
universe u v w
variable {k : Type u} [CommRing k] {I : Type v} {J : Type w}



theorem constant_onto [IsEmpty J] :
    Function.Surjective (C : k →+* MvPowerSeries J k) := by
  intro G
  refine ⟨constantCoeff G,?_⟩
  apply MvPowerSeries.ext
  intro n
  have hn : n = 0 := Finsupp.ext (fun j => isEmptyElim j)
  rw [hn,coeff_C,if_pos rfl,coeff_zero_eq_constantCoeff]

theorem finite_noetherian (k : Type u) [CommRing k] [IsNoetherianRing k]
    (J : Type w) [Fintype J] : IsNoetherianRing (MvPowerSeries J k) := by
  suffices ∀ n : ℕ, ∀ (I : Type w) [Fintype I], Fintype.card I = n →
      IsNoetherianRing (MvPowerSeries I k) from this _ J rfl
  intro n
  induction n with
  | zero =>
    intro I _ h
    letI := Fintype.card_eq_zero_iff.mp h
    exact isNoetherianRing_of_surjective k _ C constant_onto
  | succ n ih =>
    intro I _ h
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by rw [h];exact Nat.succ_pos _)
    let e := Equiv.optionSubtypeNe i
    have he := Fintype.card_congr e
    rw [Fintype.card_option,h] at he
    letI := ih _ (Nat.succ.inj he)
    letI := SeriesRing.power_noetherian (MvPowerSeries {j : I // j ≠ i} k)
    exact isNoetherianRing_of_ringEquiv _ (flatten (k:=k) (separateIndex e))

#print axioms finite_noetherian
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Series

