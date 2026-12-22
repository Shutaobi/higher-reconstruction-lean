import HigherReconstruction.LQProof
import HigherReconstruction.LKObject

/-! On the original selected full subcategory before descent the actual
cochain letters are Native.Letter. The common transferred coefficients
are classes in a specific graded Hom, not rows at arbitrary output labels.
Extend this *one* tagged family by zero only after doing the transfer. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5700
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem raw_off : Composable.Off (inc S) (raw S) := by
  intro w h
  match w with
  | [] => rfl
  | [a] => exact (h ⟨_,_,.cons rfl rfl (.nil _)⟩).elim
  | [⟨(i,j),p,a⟩,⟨(l,r),q,b⟩] =>
    have z : l ≠ j := by
      rintro rfl
      exact h ⟨i,r,.cons rfl rfl (.cons rfl rfl (.nil _))⟩
    simp only [raw,mult,dif_neg z]
  | _::_::_::_ => rfl

theorem raw_incident : IncidenceRow (inc S) (inc S) (raw S) := by
  intro w x y h c hc
  match w with
  | [] => simp [raw] at hc
  | [⟨(i,j),p,a⟩] =>
    have v : (inc S).Path i j [⟨(i,j),p,a⟩] := .cons rfl rfl (.nil _)
    obtain ⟨hx,hy⟩ := Composable.ends h v (by simp)
    rw [hx,hy]
    exact (encode_typed S i j (p+1) _ _ hc).1
  | [⟨(i,j),p,a⟩,⟨(l,r),q,b⟩] =>
    by_cases z : l = j
    · subst l
      have v : (inc S).Path i r [⟨(i,j),p,a⟩,⟨(j,r),q,b⟩] :=
        .cons rfl rfl (.cons rfl rfl (.nil _))
      obtain ⟨hx,hy⟩ := Composable.ends h v (by simp)
      rw [hx,hy]
      simp only [raw,mult] at hc
      exact (encode_typed S i r (p+q) _ _ (Finsupp.support_smul hc)).1
    · simp [raw,mult,z] at hc
  | _::_::_::_ => simp [raw] at hc

variable {A : Type} (H : Incidence A Slot.{0}) (wgt : A → ℤ) (d : ℤ)

/-- d=0 for a Taylor map, d=1 for a suspended operation. -/
abbrev Feed :=
  ∀ (w : List A) (i j : Slot.{0}), H.Path i j w → w ≠ [] →
     S.space i j (degree wgt w + d + 1)

def entries (f : Feed S H wgt d) (w : List A) : Letters k S.labels.Label :=
  if h : ∃ i j, H.Path i j w ∧ w ≠ [] then
    S.row h.choose h.choose_spec.choose (degree wgt w + d + 1)
      (f w _ _ h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2)
  else 0

variable {S H wgt d} (f : Feed S H wgt d)
local notation "AUX" => entries S H wgt d f

theorem entries_on {w : List A} {i j : Slot.{0}} (p : H.Path i j w) (ne : w ≠ []) :
    (AUX) w = S.row i j (degree wgt w + d + 1) (f w i j p ne) := by
  have h : ∃ i j, H.Path i j w ∧ w ≠ [] := ⟨i,j,p,ne⟩
  rw [entries,dif_pos h]
  obtain ⟨r,s⟩ := Composable.ends p h.choose_spec.choose_spec.1 ne
  subst i
  subst j
  rfl

theorem entries_off : Composable.Off H (AUX) := by
  intro w h
  have z : ¬ ∃ i j, H.Path i j w ∧ w ≠ [] := by
    rintro ⟨i,j,t,_⟩; exact h ⟨i,j,t⟩
  rw [entries,dif_neg z]

theorem entries_empty : (AUX) [] = 0 := by simp [entries]

theorem entries_typed : IncidenceRow H S.matrixIncidence (AUX) := by
  intro w i j p a ha
  by_cases e : w = []
  · subst w
    rw [entries_empty] at ha
    simp at ha
  rw [entries_on f p e] at ha
  exact (S.typed _ _ _ _ _ ha).1

theorem entries_grade (w : List A) (a : S.labels.Label) (ha : a ∈ ((AUX) w).support) :
    S.labels.degree a = degree wgt w + d := by
  by_cases e : w = []
  · subst w
    rw [entries_empty] at ha
    simp at ha
  by_cases z : ∃ i j, H.Path i j w
  · obtain ⟨i,j,p⟩ := z
    rw [entries_on f p e] at ha
    simpa using (S.typed _ _ _ _ _ ha).2
  · rw [entries_off f w z] at ha
    simp at ha

theorem entries_zero (w : List A)
    (z : ∀ i j (p : H.Path i j w) (ne : w ≠ []), f w i j p ne = 0) :
    (AUX) w = 0 := by
  by_cases e : w = []
  · subst w
    exact entries_empty f
  by_cases h : ∃ i j, H.Path i j w
  · obtain ⟨i,j,p⟩ := h
    rw [entries_on f p e,z]
    simp [ShiftRows.row]
  · exact entries_off f w h

#print axioms raw_off
#print axioms raw_incident
#print axioms entries_grade
#print axioms entries_zero
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
