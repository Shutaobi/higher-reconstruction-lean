import D5ActualOriginalKMExtendedMoment
import HigherReconstruction.D5GeoDimensionRoot
import HigherReconstruction.D5GeoMirror

/-! The finite Dynkin-root equation in the actual affine CBH
parameters is exactly the literal Cartan mirror condition. The
extending coordinate itself is not a finite-root coefficient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open Weyl
open scoped BigOperators
universe u

def actualD5MinusRoot (i j : Index) : Vec ℕ :=
  fun k => if i ≤ k ∧ k < j then 1 else 0

def actualD5PlusRoot (i j : Index) : Vec ℕ :=
  fun k => if k = 4 then 1
    else if k = 3 then (if j = 4 then 0 else 1)
    else if k < i then 0 else if k < j then 1 else 2

theorem actualD5MinusRoot_orthogonal : ∀ i j : Index, i < j →
    Simples.orthogonal (actualD5MinusRoot i j) = Simples.e i - Simples.e j := by
  have h : ∀ i j k : Index, i < j →
      Simples.orthogonal (actualD5MinusRoot i j) k = (Simples.e i - Simples.e j) k := by decide
  intro i j hij
  exact funext (fun k => h i j k hij)

theorem actualD5PlusRoot_orthogonal : ∀ i j : Index, i < j →
    Simples.orthogonal (actualD5PlusRoot i j) = Simples.e i + Simples.e j := by
  have h : ∀ i j k : Index, i < j →
      Simples.orthogonal (actualD5PlusRoot i j) k = (Simples.e i + Simples.e j) k := by decide
  intro i j hij
  exact funext (fun k => h i j k hij)

private theorem actualD5OrderedMirror_root {K : Type u} [Field K] (b : Vec K)
    (i j : Index) (hij : i < j) (h : b i = b j ∨ b i = -b j) :
    ∃ d : Vec ℕ, Simples.positive d ∧ Simples.momentDot b d = 0 := by
  rcases h with hm | hp
  · have he := actualD5MinusRoot_orthogonal i j hij
    refine ⟨actualD5MinusRoot i j, ⟨i, j, hij, Or.inl he⟩, ?_⟩
    rw [Simples.moment_orthogonal, he, Simples.euclidean_minus, hm, sub_self]
  · have he := actualD5PlusRoot_orthogonal i j hij
    refine ⟨actualD5PlusRoot i j, ⟨i, j, hij, Or.inr he⟩, ?_⟩
    rw [Simples.moment_orthogonal, he, Simples.euclidean_plus, hp, neg_add_cancel]

theorem actualD5AffineFiniteRootZero_iff_mirror {K : Type u} [Field K] (b : Vec K) :
    (∃ d : Vec ℕ, Simples.positive d ∧
      (∑ j : Index, (d j : K) * actualD5AffineMoment b (some j)) = 0) ↔ Mirror b := by
  change (∃ d : Vec ℕ, Simples.positive d ∧ Simples.momentDot b d = 0) ↔ Mirror b
  constructor
  · rintro ⟨d, ⟨i, j, hij, he | he⟩, hm⟩
    · rw [Simples.moment_orthogonal, he, Simples.euclidean_minus] at hm
      exact ⟨i, j, hij.ne, Or.inl (sub_eq_zero.mp hm)⟩
    · rw [Simples.moment_orthogonal, he, Simples.euclidean_plus] at hm
      exact ⟨i, j, hij.ne, Or.inr (eq_neg_iff_add_eq_zero.mpr hm)⟩
  · rintro ⟨i, j, hij, hm⟩
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact actualD5OrderedMirror_root b i j hij hm
    · apply actualD5OrderedMirror_root b j i hji
      rcases hm with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, neg_neg])

#print axioms actualD5MinusRoot_orthogonal
#print axioms actualD5PlusRoot_orthogonal
#print axioms actualD5AffineFiniteRootZero_iff_mirror
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
