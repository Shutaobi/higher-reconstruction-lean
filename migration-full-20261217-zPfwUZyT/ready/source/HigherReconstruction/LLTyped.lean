import HigherReconstruction.LLWalk
import HigherReconstruction.DiagonalSelectedObjectwise
/-! The transferred matrix has the same active cells and the same
suspended grading. Empty paths do not introduce any padded labels. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400

variable {O : Type z} {H : Incidence A O} {H' : Incidence B O}
    {L : Layout O N} {a : Fin 4} {δ : Mat k A N} {g : A → ℤ} {h : B → ℤ}
    {F : List A → Letters k B}

theorem walk_grade (d : IsGrade g (fun _ => 0) (fun _ => 0) 0 δ)
    {i j : Fin N} {w : List A} (p : Walk δ i j w) : degree g w = 0 := by
  induction p with
  | done _ => rfl
  | edge ha _ ih =>
    have gr := d _ _ _ ha
    simp only [add_zero,sub_zero] at gr
    rw [degree,List.map_cons,List.sum_cons,gr,zero_add]
    exact ih

theorem walk_typed (d : L.Typed H a a δ)
    {i j : Fin N} {w : List A} (p : Walk δ i j w) :
    H.Path (L.atSlot a i) (L.atSlot a j) w ∧
    (w ≠ [] → i ∈ L.active a ∧ j ∈ L.active a) := by
  induction p with
  | done _ => exact ⟨.nil _,fun h => False.elim (h rfl)⟩
  | edge ha p ih =>
    obtain ⟨u,v,f,g⟩ := d _ _ _ ha
    refine ⟨.cons f g ih.1,fun _ => ⟨u,?_⟩⟩
    cases p with
    | done => exact v
    | edge => exact (ih.2 (by simp)).2

def IncidenceRow (H : Incidence A O) (H' : Incidence B O)
    (F : List A → Letters k B) : Prop :=
  ∀ ⦃w x y⦄, H.Path x y w → ∀ b ∈ (F w).support, H'.source b = x ∧ H'.target b = y

theorem image_typed (d : L.Typed H a a δ) (f : IncidenceRow H H' F) :
    L.Typed H' a a (image F δ) := by
  intro i j b hb
  obtain ⟨w,hw,p,s⟩ := image_support δ F i j b hb
  obtain ⟨u,v⟩ := walk_typed d p
  exact ⟨(v hw).1,(v hw).2,f u b s⟩

theorem image_grade (d : IsGrade g (fun _ => 0) (fun _ => 0) 0 δ)
    (f : ∀ w, w ≠ [] → ∀ b ∈ (F w).support, h b = degree g w) :
    IsGrade h (fun _ => 0) (fun _ => 0) 0 (image F δ) := by
  intro i j b hb
  obtain ⟨w,hw,p,s⟩ := image_support δ F i j b hb
  simpa only [walk_grade d p,add_zero,sub_zero] using f w hw b s

#print axioms image_typed
#print axioms image_grade

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
