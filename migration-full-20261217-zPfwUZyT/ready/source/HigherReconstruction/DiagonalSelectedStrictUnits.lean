import HigherReconstruction.DiagonalSelectedFullPacket
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open HHBarMap BarTriangular
universe u v w z
variable {k : Type u} {h : Type v} [Field k] [Field h]
  {A : Type w} {B : Type z}
/-- Strict units on the exact Taylor rows survive the same scalar inclusion
or embedding. The equality on the unit word and the vanishing on all
longer unit-containing words are reflected separately. -/
theorem rows_strict_iff (f : k →+* h) (u : A) (v : B)
    (R : List A → Letters k B) :
    Strict u v (rows f R) ↔ Strict u v R := by
  constructor
  · intro t
    refine ⟨?_,?_⟩
    · apply row_inj f
      have H := t.unit
      change rowChange f B (R [u]) = Finsupp.single v 1 at H
      simpa only [row_single,map_one] using H
    · intro w hw hl
      apply row_inj f
      have H := t.higher w hw hl
      change rowChange f B (R w) = 0 at H
      simpa only [map_zero] using H
  · intro t
    refine ⟨?_,?_⟩
    · change rowChange f B (R [u]) = Finsupp.single v 1
      rw [t.unit,row_single,map_one]
    · intro w hw hl
      change rowChange f B (R w) = 0
      rw [t.higher w hw hl,map_zero]

theorem strict_transport (i : k →+* h) {l : Type*} [Field l] (j : k →+* l)
    (u : A) (v : B) (R : List A → Letters k B)
    (w : Strict u v (rows i R)) : Strict u v (rows j R) :=
  (rows_strict_iff j u v R).mpr ((rows_strict_iff i u v R).mp w)

/-- Both chosen anchors sometimes have distinct diagonal unit labels
(singleton subsets of the same incidence table). Their normalized
Taylor rows pass to the new field without changing either label. -/
theorem strict_two_anchors (i : k →+* h) {l : Type*} [Field l] (j : k →+* l)
    {C : Type*} {O : Type*} {H : Incidence A O} {t e : O} {N : ℕ}
    (R : ChosenGenerator k A B N H t) (P : AnchoredArrow k A C H e)
    (u₀ : C) (u₁ : B) (v₀ : HomLabel H e e) (v₁ : HomLabel H t t)
    (w₀ : Strict u₀ v₀ (P.change i).arrow)
    (w₁ : Strict u₁ v₁ (R.change i).arrow) :
    Strict u₀ v₀ (P.change j).arrow ∧ Strict u₁ v₁ (R.change j).arrow :=
  ⟨strict_transport i j u₀ v₀ P.arrow w₀,
   strict_transport i j u₁ v₁ R.arrow w₁⟩

#print axioms strict_two_anchors
#print axioms rows_strict_iff
#print axioms strict_transport
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
