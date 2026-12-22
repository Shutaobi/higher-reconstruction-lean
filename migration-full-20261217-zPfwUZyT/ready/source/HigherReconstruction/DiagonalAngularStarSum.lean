import HigherReconstruction.DiagonalAngularStarOperator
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

/- Repeated colours do not collapse the permutation multiplicity:
   one list entry is retained for every permutation of the flags. -/
def stars (m : Cell I n) (a : ℤ) : List (Decorated B 0 n) :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).toList.map
    (fun σ : Equiv.Perm (Fin n) => decoration B (m.word ∘ σ) a)

omit [CharZero k] in
theorem stars_binding (m : Cell I n) (a : ℤ) (b : ℤ × Finset I)
    (G : Decorated B 0 n) (h : G ∈ stars B m a) :
    Binding (fun _ : Fin 1 => key m b) G := by
  obtain ⟨σ,_,rfl⟩ := List.mem_map.mp h
  exact binding B m σ a b

variable [LinearOrder K] (μ : Measure K k 0 n)

theorem stars_sum (m : Cell I n) (b : ℤ × Finset I) (w : Fin n → E B) (a : ℤ)
    (hμ : μ.weight (graph n) = (n.factorial:k)⁻¹) :
    evaluate μ (stars B m a) (signs B w) (sample o (fun _ => key m b) w) =
      Weight.χ k a • ((period k (key m b).r • vector o k b.2) *
        average B m.word (letterTensor (B.basic ∘ w))) := by
  rw [evaluate,combine,stars,List.map_map,List.map_map,
      ← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  rw [average,LinearMap.smul_apply,LinearMap.sum_apply,mul_smul_comm,
    Finset.mul_sum,Finset.smul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have e := single_term B o μ m b w σ a
  rw [hμ,smul_comm ((n.factorial:k)⁻¹) (Weight.χ k a)] at e
  exact e

theorem stars_read (m : Cell I n) (b : ℤ × Finset I) (w : Fin n → E B)
    (hμ : μ.weight (graph n) = (n.factorial:k)⁻¹) :
    evaluate μ (stars B m (Cut.reorderEuler o (key m b)))
        (signs B w) (sample o (fun _ => key m b) w) =
      B.basic.repr.symm (Cut.singleton B o (key m b) (List.ofFn w)) := by
  rw [stars_sum B o μ m b w _ hμ,Cut.singleton_read,Cut.eulerTerm,
    map_smul,LinearEquiv.symm_apply_apply]

#print axioms stars_binding
#print axioms stars_sum
#print axioms stars_read

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

