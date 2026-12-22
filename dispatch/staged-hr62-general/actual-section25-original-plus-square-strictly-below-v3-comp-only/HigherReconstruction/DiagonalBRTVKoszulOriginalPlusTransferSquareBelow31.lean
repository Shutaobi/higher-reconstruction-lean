import HigherReconstruction.DiagonalBRTVKoszulOriginalWordSquareGrade31
import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusTransferFirstLength31

/-! For the same positive insertion and target map, short-word defect
vanishing forces square vanishing strictly below the cutoff. At the
first untreated word the square only has the length-one component;
this last claim does not use the untreated word's defect equation. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.HHBarMap
  HigherReconstruction.HHPrimitive.COS.Back
  HigherReconstruction.Characteristic.Unfold
universe u
variable {k A : Type u} [Field k]
  (X : HigherReconstruction.HHPrimitive.COS.AlgebraDG k) (g : A → ℤ)
  (m : List A → Letters k A) (F : Words k A →ₗ[k] X.T)
local notation "B" => (insertionBar g m)
local notation "E" => (originalPlusTransferDefect31 X g m F)
local notation "U" => (LinearMap.comp B B)

theorem originalPlusTransfer_square_fil31
    (hm : Parity g g 1 m) (hF : Weight X g 1 F)
    (hu : ∀ a, m [a] = 0) (h₀ : F (word []) = 0)
    (hB : ∀ w, B (word w) ∈ BarTriangular.Homogeneous k g (degree g w+1))
    (hOne : ∀ (j : ℤ) (x : Letters k A), (∀ a ∈ x.support, g a = j) →
      F (BarTriangular.letter x) = 0 → x = 0)
    (n : ℕ) : Fil n E → Fil n U := by
  induction n with
  | zero =>
    intro _ w h
    exact (Nat.not_lt_zero w.length h).elim
  | succ n ih =>
    intro lower w len
    have below : Fil n U := ih (lower.mono (Nat.le_succ n))
    by_cases previous : w.length < n
    · exact below w previous
    have same : w.length = n := by omega
    by_cases empty : w = []
    · subst w
      have b₀ : B (word ([] : List A)) = 0 :=
        short_zero (originalPlusInsertion_mem_short31 g m hu [])
      change B (B (word [])) = 0
      rw [b₀,map_zero]
    have belowW : Fil w.length U := by
      rw [same]
      exact below
    have primitive : U (word w) = BarTriangular.letter (corestrict (U (word w))) :=
      originalPlusInsertion_firstLength_square_letter31 g m hm empty belowW
    have first : X.d (E (word w)) = -F (U (word w)) :=
      originalPlusTransfer_firstLength31 X g m F hm hF hu h₀ w
        (lower.mono (Nat.le_of_lt len))
    rw [lower w len,map_zero] at first
    have im : F (U (word w)) = 0 := neg_eq_zero.mp first.symm
    have imLetter : F (BarTriangular.letter (corestrict (U (word w)))) = 0 := by
      rw [← primitive]
      exact im
    have kills : corestrict (U (word w)) = 0 :=
      hOne (degree g w+2) _ (originalWordSquare_corestrictGrade31 g B hB w) imLetter
    rw [primitive,kills,map_zero]

theorem originalPlusTransfer_firstUnprocessed_squareLetter31
    (hm : Parity g g 1 m) (hF : Weight X g 1 F)
    (hu : ∀ a, m [a] = 0) (h₀ : F (word []) = 0)
    (hB : ∀ w, B (word w) ∈ BarTriangular.Homogeneous k g (degree g w+1))
    (hOne : ∀ (j : ℤ) (x : Letters k A), (∀ a ∈ x.support, g a = j) →
      F (BarTriangular.letter x) = 0 → x = 0)
    {w : List A} (ne : w ≠ []) (lower : Fil w.length E) :
    U (word w) = BarTriangular.letter (corestrict (U (word w))) :=
  originalPlusInsertion_firstLength_square_letter31 g m hm ne
    (originalPlusTransfer_square_fil31 X g m F hm hF hu h₀ hB hOne w.length lower)

#print axioms originalPlusTransfer_square_fil31
#print axioms originalPlusTransfer_firstUnprocessed_squareLetter31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
