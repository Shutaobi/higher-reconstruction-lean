import HigherReconstruction.PeifferCountBar
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation
open scoped Classical
universe u v w z
variable {k : Type u} {h : Type v} [Field k] [Field h] {A : Type w} {B : Type z}
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 110000

def rows (f : k →+* h) (q : List A → Letters k B) : List A → Letters h B :=
  fun w => rowChange f B (q w)

theorem expand_change_word (f : k →+* h) (q : List A → Letters k B) (w : List A) :
    wordChange f B (expand q (word w)) = expand (rows f q) (word w) := by
  rw [expand_word,expand_word,map_list_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  change wordChange f B ((a.map (letter ∘ q)).prod) = _
  rw [map_list_prod,List.map_map]
  congr 1
  apply List.map_congr_left
  intro b _
  exact word_letter f (q b)

theorem expand_change (f : k →+* h) (q : List A → Letters k B) (x : Words k A) :
    wordChange f B (expand q x) = expand (rows f q) (wordChange f A x) := by
  rw [wordChange_row f x]
  exact comb_change f (wordChange f B).toAddMonoidHom (word_smul f) _ _
    (fun i => expand_change_word f q (FreeMonoid.toList i)) x

/-- The actual tensor coalgebra chain equality with the prescribed higher
Taylor rows, as in E′→End(T). This does not replace the obligation to realize
those actual endomorphism operations and the induced H* basis. -/
def CoalChain (g : A → ℤ) (g' : B → ℤ) (a : Ops k A) (b : Ops k B)
    (q : List A → Letters k B) : Prop :=
  ∀ w : List A, expand q (insertionBar g a (word w)) =
    insertionBar g' b (expand q (word w))

theorem coalChain_iff (f : k →+* h) {g : A → ℤ} {g' : B → ℤ}
    {a : Ops k A} {b : Ops k B} {q : List A → Letters k B} :
    CoalChain g g' (ops f a) (ops f b) (rows f q) ↔ CoalChain g g' a b q := by
  have H (w : List A) : expand (rows f q) (insertionBar g (ops f a) (word w)) =
      wordChange f B (expand q (insertionBar g a (word w))) := by
    rw [expand_change,insert_word]
  have G (w : List A) : insertionBar g' (ops f b) (expand (rows f q) (word w)) =
      wordChange f B (insertionBar g' b (expand q (word w))) := by
    rw [insert_all,expand_change_word]
  constructor
  · intro P w
    apply word_inj f
    rw [← H,← G]
    exact P w
  · intro P w
    rw [H,G,P w]

theorem cover_arrows [Countable A] [Countable B] (q : List A → Letters k B) :
    Cover (fun L : Subfield k => ∃ q₀, rows L.subtype q₀ = q) := by
  refine Cover.imp (Cover.all (P:=fun w : List A => fun L : Subfield k =>
    ∃ y, rowChange L.subtype B y = q w) (fun w => Cover.rows (q w))) ?_
  intro L H
  choose p h using H
  exact ⟨p,funext h⟩

#print axioms expand_change_word
#print axioms expand_change
#print axioms coalChain_iff
#print axioms cover_arrows
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
