import HigherReconstruction.DiagonalAngularFaceManyGrounds
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

namespace ManyGrounds
theorem nonzero_selection (j : Fin n) (S : Fin 1 ⊕ Fin n → Fin 2 × Fin n)
    (y : K) (x : Fin n → K) (hn : (selected j S 0 y x).det ≠ 0) :
    ∃ π : Equiv.Perm (Fin 1 ⊕ Fin n), S = standard j ∘ π := by
  let p : Fin 1 ⊕ Fin n → Fin 1 ⊕ Fin n :=
    fun v => if (S v).1 = 0 then .inr (S v).2 else .inl 0
  have e : S = standard j ∘ p := by
    funext v
    by_cases z : (S v).1 = 0
    · rcases w : S v with ⟨s,i⟩
      have k : s = 0 := by simpa [w] using z
      simp [p,w,k,standard]
    · have hv : (S v).2 = j :=
        Classical.byContradiction fun hi => hn (killed_row j S y x v z hi)
      rcases w : S v with ⟨s,i⟩
      have k : s = 1 := by
        have m : s ≠ 0 := by simpa [w] using z
        fin_cases s <;> simp_all
      have a : i = j := by simpa [w] using hv
      simp [p,w,k,a,standard]
  have hi : Function.Injective p := by
    intro a b h
    by_contra ne
    have eq : S a = S b := by rw [e]; exact congrArg (standard j) h
    exact hn (duplicate j S ne eq y x)
  exact ⟨Equiv.ofBijective p ⟨hi,Finite.surjective_of_injective hi⟩, e⟩

theorem determinant_cases (j : Fin n) (S : Fin 1 ⊕ Fin n → Fin 2 × Fin n)
    (y : K) (x : Fin n → K) :
    (selected j S 0 y x).det = 0 ∨
      ∃ π : Equiv.Perm (Fin 1 ⊕ Fin n), S = standard j ∘ π ∧
        (selected j S 0 y x).det =
          (Equiv.Perm.sign π : ℤ) * (cauchy y * ∏ i, cauchy (x i)) := by
  by_cases h : (selected j S 0 y x).det = 0
  · exact Or.inl h
  · obtain ⟨p,hp⟩ := nonzero_selection j S y x h
    exact Or.inr ⟨p,hp,by rw [hp,permuted_det]⟩

#print axioms nonzero_selection
#print axioms determinant_cases
end ManyGrounds

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

