import Mathlib.Topology.Sets.Opens

/-!
The five ordered residual K–M pivots on the standard four projective
factors. Here uᵢ and vᵢ denote the two actual pulled-back nonvanishing
opens when this finite lattice lemma is applied. The intersection of
two pivots lies inside every intermediate pivot, independently of any
relations on the points. This is an intersection lemma, not a proof of
the projective model's existence or of the pivots' joint coverage.
-/

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap

open TopologicalSpace
universe u
variable {X : Type u} [TopologicalSpace X]

/-- r=0,...,4 corresponds to the original A₁,...,A₅. -/
def kmResidualPivotOpen (U V : Fin 4 → Opens X) (r : Fin 5) : Opens X :=
  ⨅ j : Fin 4, if j.val < r.val then U j else V j

theorem kmResidualPivotOpen_le_middle (U V : Fin 4 → Opens X) {a b c : Fin 5}
    (hab : a ≤ b) (hbc : b ≤ c) :
    kmResidualPivotOpen U V a ⊓ kmResidualPivotOpen U V c ≤ kmResidualPivotOpen U V b := by
  apply le_iInf
  intro j
  by_cases hj : j.val < b.val
  · have hc : j.val < c.val := lt_of_lt_of_le hj (show b.val ≤ c.val from hbc)
    have h : kmResidualPivotOpen U V c ≤ (if j.val < c.val then U j else V j) :=
      iInf_le (fun k : Fin 4 => if k.val < c.val then U k else V k) j
    rw [if_pos hc] at h
    rw [if_pos hj]
    exact inf_le_right.trans h
  · have ha : ¬j.val < a.val := fun hh => hj (lt_of_lt_of_le hh (show a.val ≤ b.val from hab))
    have h : kmResidualPivotOpen U V a ≤ (if j.val < a.val then U j else V j) :=
      iInf_le (fun k : Fin 4 => if k.val < a.val then U k else V k) j
    rw [if_neg ha] at h
    rw [if_neg hj]
    exact inf_le_left.trans h

theorem kmResidualPivotOpen_inter_middle (U V : Fin 4 → Opens X) {a b c : Fin 5}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (kmResidualPivotOpen U V a ⊓ kmResidualPivotOpen U V b) ⊓ kmResidualPivotOpen U V c =
      kmResidualPivotOpen U V a ⊓ kmResidualPivotOpen U V c :=
  le_antisymm
    (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    (le_inf (le_inf inf_le_left (kmResidualPivotOpen_le_middle U V hab hbc)) inf_le_right)

theorem kmResidualPivotOpen_interval_iInf (U V : Fin 4 → Opens X) {a c : Fin 5}
    (hac : a ≤ c) :
    (⨅ j : {b : Fin 5 // a ≤ b ∧ b ≤ c}, kmResidualPivotOpen U V j.1) =
      kmResidualPivotOpen U V a ⊓ kmResidualPivotOpen U V c := by
  let J := {b : Fin 5 // a ≤ b ∧ b ≤ c}
  let left : J := ⟨a, le_rfl, hac⟩
  let right : J := ⟨c, hac, le_rfl⟩
  refine le_antisymm ?_ (le_iInf (fun j => kmResidualPivotOpen_le_middle U V j.2.1 j.2.2))
  exact le_inf (iInf_le (fun j : J => kmResidualPivotOpen U V j.1) left)
    (iInf_le (fun j : J => kmResidualPivotOpen U V j.1) right)

#print axioms kmResidualPivotOpen_le_middle
#print axioms kmResidualPivotOpen_inter_middle
#print axioms kmResidualPivotOpen_interval_iInf

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
