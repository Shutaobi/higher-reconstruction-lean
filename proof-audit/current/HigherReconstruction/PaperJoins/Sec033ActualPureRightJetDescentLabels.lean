import HigherReconstruction.PaperJoins.Sec033ActualPureRightJetDescent
import HigherReconstruction.PeifferJetLabels

/-! The actual finite-variable label change for right-only descent.
The existing exact variable-renaming map commutes with coefficient
extension. Transport a right equality along its inverse, descend on the
same variables, then compose with that very renaming. No contact
multiplier is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Disk
open Moser.AffineZariski Moser.InverseLimit MvPowerSeries
universe u v w z
variable {k : Type u} [Field k] {I : Type z} [Fintype I]
  {J : Type v} [Fintype J]
variable (K : Type w) [Field K] [Algebra k K]

theorem right_descent_labels33
    (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (card : Fintype.card I = Fintype.card J)
    (F : MvPowerSeries I k) (G : MvPowerSeries J k)
    (e : MvPowerSeries I K ≃ₐ[K] MvPowerSeries J K)
    (h : e (MvPowerSeries.map (algebraMap k K) F) =
      MvPowerSeries.map (algebraMap k K) G) :
    ∃ σ : MvPowerSeries I k ≃ₐ[k] MvPowerSeries J k, σ F = G := by
  classical
  let a : I ≃ J := Fintype.equivOfCardEq card
  let q := (rename K a).symm.trans e
  have eq : q (MvPowerSeries.map (algebraMap k K) (rename k a F)) =
      MvPowerSeries.map (algebraMap k K) G := by
    rw [← rename_map K a F]
    change e ((rename K a).symm (rename K a (MvPowerSeries.map (algebraMap k K) F))) = _
    rw [AlgEquiv.symm_apply_apply]
    exact h
  obtain ⟨σ,hσ⟩ := right_descent33 ch nul (rename k a F) G q eq
  exact ⟨(rename k a).trans σ,hσ⟩

#print axioms right_descent_labels33
end HigherReconstruction.ContactDescent.Disk
end
