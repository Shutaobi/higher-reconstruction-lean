import HigherReconstruction.KXMark
/-! Regression: the old unmarked Valid equations alone do not attest
identity returns. Mutating only the arrows, homotopies and the two
putative unit coordinates to zero preserves precisely those equations.
This negative control is not used as a retraction. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap
open PointRecovery.Morita DiagonalEnriched DiagonalTower
open scoped Classical
universe u v w z a
variable {k : Type u} [Field k] {A : Type w} {O : Type z} {N : ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 5100
namespace ActiveRows

theorem no_empty {L : Layout O N} {unit : O → A} {o : O} {i : Fin 4} :
    IsEmpty (Mark L unit o i (0 : Mat k A N)) := by
  refine ⟨fun z => ?_⟩
  have e := congrArg (fun v : Mat k A N => v z.r z.r (unit o)) z.diagonal
  simp [atom] at e

variable {L : Layout O N} {H : Incidence A O} {V : Type*} {t e : O}
    {fgt : O → O} {g : A → ℤ} {a : V → ℤ}
    (R : ChosenGenerator k A V N H t)
def erased : ChosenGenerator k A V N H t :=
  { R with cells := ⟨R.cells.twist,0,0,0,0,0,0,0,0⟩ }

theorem still_unmarked (v : R.Valid L fgt e g a) :
    (erased R).Valid L fgt e g a := by
  have tx (i j : Fin 4) : L.Typed H i j (0 : Mat k A N) := by
    intro r s b hb
    simp at hb
  have gx (n : ℤ) : IsGrade g (fun _ => 0) (fun _ => 0) n (0 : Mat k A N) := by
    intro r s b hb
    simp at hb
  have d (i j : Fin 4) : diff R.base (R.cells.twist i) (R.cells.twist j) 0 = 0 := by
    obtain ⟨f,h⟩ := unary_lin R.base (R.cells.twist i) (R.cells.twist j)
    exact (h 0).symm.trans (map_zero f)
  have b (i j : Fin 4) : diff R.base (R.cells.twist i) (R.cells.twist i) 0 =
      comp R.base (R.cells.twist i) (R.cells.twist j) (R.cells.twist i) 0 0 - 0 := by
    obtain ⟨f,h⟩ := left_lin R.base (R.cells.twist i) (R.cells.twist j) (R.cells.twist i) 0
    rw [d,sub_zero]
    exact (map_zero f).symm.trans (h 0)
  refine ⟨v.chosen,?_,?_,v.minimal,v.curved_zero,v.target_grade,v.target_square,
    v.arrow_zero,v.arrow_grade,v.chain,v.inverse⟩
  · exact ⟨v.incidence.t_zero,v.incidence.e_zero,v.incidence.twists,tx 0 0,tx 1 1,
      tx 0 2,tx 2 0,tx 0 0,tx 1 3,tx 3 1,tx 1 1⟩
  · exact ⟨v.thick.strictly,v.thick.twist_grade,v.thick.mc,⟨gx _,gx _⟩,
      ⟨gx _,gx _,gx _⟩,⟨gx _,gx _,gx _⟩,d 0 2,d 2 0,d 1 3,d 3 1,b 0 2,b 1 3⟩

theorem no_unit_recovery (v : R.Valid L fgt e g a) (unit : O → A) :
    ∃ C : ChosenGenerator k A V N H t, C.Valid L fgt e g a ∧
       C.base = R.base ∧ C.cells.twist = R.cells.twist ∧ C.arrow = R.arrow ∧
       IsEmpty (Mark L unit t 0 C.cells.t) ∧ IsEmpty (Mark L unit e 1 C.cells.e) :=
  ⟨erased R,still_unmarked R v,rfl,rfl,rfl,no_empty,no_empty⟩

#print axioms no_empty
#print axioms erased
#print axioms still_unmarked
#print axioms no_unit_recovery
end ActiveRows
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
