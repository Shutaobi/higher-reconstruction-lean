import HigherReconstruction.DiagonalSelectedStrictUnits
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation
universe u v w z
variable {k : Type u} {K : Type v} [Field k] [Field K] {A : Type w} {O : Type z}

/-- Paths follow the matrix row/column convention: the actual dg arrow has
source column and target row. Concatenation here is in the order used by the
finite twisted-cell product, without reversing the algebra. -/
inductive Incidence.Path (H : Incidence A O) : O → O → List A → Prop
  | nil (x : O) : H.Path x x []
  | cons {x y z : O} {a : A} {w : List A}
      (source : H.source a = x) (target : H.target a = y)
      (rest : H.Path y z w) : H.Path x z (a::w)

/-- The extra objectwise hypotheses of strict unital dg rectification.
Neither underlying square-zero arithmetic nor quasi-isomorphisms on the
two diagonal corners supply mixed incidence and mixed unit rules. -/
structure Objectwise (H : Incidence A O) (g : A → ℤ)
    (unit : O → A) (m : Ops k A) : Prop where
  minimal : Minimal g m
  unit_src : ∀ x, H.source (unit x) = x
  unit_tgt : ∀ x, H.target (unit x) = x
  unit_degree : ∀ x, g (unit x) = -1
  typed : ∀ {w x y}, H.Path x y w → ∀ a ∈ (m w).support,
    H.source a = x ∧ H.target a = y
  off : ∀ w, (¬ ∃ x y, H.Path x y w) → m w = 0
  lunit : ∀ a, m [unit (H.source a),a] = Finsupp.single a (-1)
  runit : ∀ a, m [a,unit (H.target a)] = Finsupp.single a (koszulSign k (g a))
  vanish : ∀ w, (∃ x, unit x ∈ w) → w.length ≠ 2 → m w = 0

theorem objectwise_iff (f : k →+* K) (H : Incidence A O) (g : A → ℤ)
    (unit : O → A) (m : Ops k A) :
    Objectwise H g unit (ops f m) ↔ Objectwise H g unit m := by
  have zero (w : List A) : ops f m w = 0 ↔ m w = 0 :=
    ⟨fun h => row_inj f (h.trans (map_zero _).symm),
     fun h => by rw [ops,h,map_zero]⟩
  have li (a : A) : ops f m [unit (H.source a),a] = Finsupp.single a (-1) ↔
      m [unit (H.source a),a] = Finsupp.single a (-1) := by
    rw [ops,← map_one f,← map_neg,← row_single]
    apply (row_inj f).eq_iff
  have ri (a : A) : ops f m [a,unit (H.target a)] = Finsupp.single a (koszulSign K (g a)) ↔
      m [a,unit (H.target a)] = Finsupp.single a (koszulSign k (g a)) := by
    rw [ops,← sign_change f,← row_single]
    apply (row_inj f).eq_iff
  constructor
  · intro h
    refine ⟨(minimal_iff f ..).mp h.minimal,h.unit_src,h.unit_tgt,h.unit_degree,
      ?_,fun w hw => (zero w).mp (h.off w hw),fun a => (li a).mp (h.lunit a),
      fun a => (ri a).mp (h.runit a),fun w hu hw => (zero w).mp (h.vanish w hu hw)⟩
    intro w x y hw a ha
    exact h.typed hw a (by simpa only [ops,row_support] using ha)
  · intro h
    refine ⟨(minimal_iff f ..).mpr h.minimal,h.unit_src,h.unit_tgt,h.unit_degree,
      ?_,fun w hw => (zero w).mpr (h.off w hw),fun a => (li a).mpr (h.lunit a),
      fun a => (ri a).mpr (h.runit a),fun w hu hw => (zero w).mpr (h.vanish w hu hw)⟩
    intro w x y hw a ha
    exact h.typed hw a (by simpa only [ops,row_support] using ha)

#print axioms objectwise_iff
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
