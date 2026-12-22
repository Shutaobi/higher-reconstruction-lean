import HigherReconstruction.DiagonalSelectedTwists
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation
open scoped Classical
universe u v w
variable {k : Type u} {h : Type v} [Field k] [Field h] {A : Type w} {N : ℕ}
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 150000

/-- Coordinates of two literal finite triangulated presentations. The carrier
is a fixed finite list of shifted cells, with matrices extended by zero in the
unused blocks. Both generation directions include a particular closed arrow,
a return arrow, and a particular inverse homotopy. -/
structure TwoGeneration (k : Type u) [Field k] (A : Type w) (N : ℕ) where
  twist : Fin 4 → Mat k A N
  e : Mat k A N
  t : Mat k A N
  inT : Mat k A N
  outT : Mat k A N
  homT : Mat k A N
  inE : Mat k A N
  outE : Mat k A N
  homE : Mat k A N

namespace TwoGeneration
variable (B : TwoGeneration k A N)
def change (f : k →+* h) : TwoGeneration h A N :=
  ⟨matrixChange f ∘ B.twist, matrixChange f B.e, matrixChange f B.t,
   matrixChange f B.inT, matrixChange f B.outT, matrixChange f B.homT,
   matrixChange f B.inE, matrixChange f B.outE, matrixChange f B.homE⟩

/-- Twisted module vertices, signed chain maps, and the two actual retract
equations. [e,t] are unit representatives in the chosen retract corners.
Composition and unit representatives are in the same chosen signed
suspension convention, as read in the finite model; scalar transport
never changes this convention. -/
structure Valid (m : Ops k A) (g : A → ℤ) (s : Fin N → ℤ) : Prop where
  strictly : ∀ a i j, j ≤ i → B.twist a i j = 0
  twist_grade : ∀ a, IsGrade g s s 0 (B.twist a)
  mc : ∀ a, curved m (B.twist a) = 0
  unit_grade : IsGrade g s s (-1) B.e ∧ IsGrade g s s (-1) B.t
  t_epi : IsGrade g s s (-1) B.inT ∧ IsGrade g s s (-1) B.outT ∧ IsGrade g s s (-2) B.homT
  e_epi : IsGrade g s s (-1) B.inE ∧ IsGrade g s s (-1) B.outE ∧ IsGrade g s s (-2) B.homE
  t_in : diff m (B.twist 0) (B.twist 2) B.inT = 0
  t_out : diff m (B.twist 2) (B.twist 0) B.outT = 0
  e_in : diff m (B.twist 1) (B.twist 3) B.inE = 0
  e_out : diff m (B.twist 3) (B.twist 1) B.outE = 0
  t_back : diff m (B.twist 0) (B.twist 0) B.homT =
    comp m (B.twist 0) (B.twist 2) (B.twist 0) B.inT B.outT - B.t
  e_back : diff m (B.twist 1) (B.twist 1) B.homE =
    comp m (B.twist 1) (B.twist 3) (B.twist 1) B.inE B.outE - B.e

theorem change_valid (f : k →+* h) (m : Ops k A) (g : A → ℤ) (s : Fin N → ℤ) :
    (B.change f).Valid (ops f m) g s ↔ B.Valid m g s := by
  have z (x : Mat k A N) : matrixChange f x = 0 ↔ x = 0 := by
    rw [← (matrixChange f).map_zero, (matrix_inj f).eq_iff]
  constructor
  · intro H
    refine ⟨fun a => (strict_iff f _).mp (H.strictly a),
      fun a => (grade_iff f ..).mp (H.twist_grade a), fun a => (z _).mp ?_,
      ⟨(grade_iff f ..).mp H.unit_grade.1,(grade_iff f ..).mp H.unit_grade.2⟩,
      ⟨(grade_iff f ..).mp H.t_epi.1,(grade_iff f ..).mp H.t_epi.2.1,(grade_iff f ..).mp H.t_epi.2.2⟩,
      ⟨(grade_iff f ..).mp H.e_epi.1,(grade_iff f ..).mp H.e_epi.2.1,(grade_iff f ..).mp H.e_epi.2.2⟩,
      (z _).mp ?_,(z _).mp ?_,(z _).mp ?_,(z _).mp ?_,matrix_inj f ?_,matrix_inj f ?_⟩
    · rw [curved_change]; exact H.mc _
    · rw [diff_change]; exact H.t_in
    · rw [diff_change]; exact H.t_out
    · rw [diff_change]; exact H.e_in
    · rw [diff_change]; exact H.e_out
    · rw [map_sub,diff_change,comp_change]; exact H.t_back
    · rw [map_sub,diff_change,comp_change]; exact H.e_back
  · intro H
    refine ⟨fun a => (strict_iff f _).mpr (H.strictly a),
      fun a => (grade_iff f ..).mpr (H.twist_grade a), fun a => ?_,
      ⟨(grade_iff f ..).mpr H.unit_grade.1,(grade_iff f ..).mpr H.unit_grade.2⟩,
      ⟨(grade_iff f ..).mpr H.t_epi.1,(grade_iff f ..).mpr H.t_epi.2.1,(grade_iff f ..).mpr H.t_epi.2.2⟩,
      ⟨(grade_iff f ..).mpr H.e_epi.1,(grade_iff f ..).mpr H.e_epi.2.1,(grade_iff f ..).mpr H.e_epi.2.2⟩,
      ?_,?_,?_,?_,?_,?_⟩
    all_goals dsimp only [change,Function.comp_apply]
    · rw [← curved_change,H.mc,map_zero]
    · rw [← diff_change,H.t_in,map_zero]
    · rw [← diff_change,H.t_out,map_zero]
    · rw [← diff_change,H.e_in,map_zero]
    · rw [← diff_change,H.e_out,map_zero]
    · rw [← diff_change,← comp_change,← map_sub,H.t_back]
    · rw [← diff_change,← comp_change,← map_sub,H.e_back]

#print axioms change_valid
end TwoGeneration
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
