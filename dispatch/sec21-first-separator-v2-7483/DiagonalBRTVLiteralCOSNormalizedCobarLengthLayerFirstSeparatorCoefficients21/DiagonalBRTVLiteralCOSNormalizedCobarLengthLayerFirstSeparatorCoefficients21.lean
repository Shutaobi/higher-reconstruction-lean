import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarMergeLeadingClean21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthLayerCoefficientRead21

/-! On the original clean-word basis, erase the separator after the
first letter if it is present. The coefficient is the signed first
split coefficient. Linear extension uses the actual Finsupp basis
and preserves the exact original letter-length submodule. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarCoderivation
variable {J : ℤ → Type}

def normalizedCobFirstSeparatorWord21 (k : Type) [Field k] (u : Sigma J) :
    List (CleanBlock21 u) → Words k (CleanBlock21 u)
  | a::b::xs => if a.val.val.length = 1 then
      koszulSign k (normalizedCobCleanBlockDegree21 a) •
        word (normalizedCobMergeLeadingClean21 u a b::xs) else 0
  | _ => 0

def normalizedCobFirstSeparatorCoordinates21 (k : Type) [Field k] (u : Sigma J) :
    Words k (CleanBlock21 u) →ₗ[k] Words k (CleanBlock21 u) :=
  Finsupp.linearCombination k (fun w => normalizedCobFirstSeparatorWord21 k u (FreeMonoid.toList w))

variable {k : Type} [Field k] (u : Sigma J)

theorem normalizedCobFirstSeparatorWord_cut21 (a b : CleanBlock21 u) (xs : List (CleanBlock21 u))
    (ha : a.val.val.length = 1) :
    normalizedCobFirstSeparatorWord21 k u (a::b::xs) =
      koszulSign k (normalizedCobCleanBlockDegree21 a) •
        word (normalizedCobMergeLeadingClean21 u a b::xs) := if_pos ha

theorem normalizedCobFirstSeparatorCoordinates_single21 (w : FreeMonoid (CleanBlock21 u)) (r : k) :
    normalizedCobFirstSeparatorCoordinates21 k u (Finsupp.single w r) =
      r • normalizedCobFirstSeparatorWord21 k u (FreeMonoid.toList w) :=
  Finsupp.linearCombination_single k r w

private theorem normalizedCobExactCoefficients_word_mem21 (n : ℕ) (xs : List (CleanBlock21 u))
    (hx : normalizedCobCleanLetterLength21 u (FreeMonoid.ofList xs) = n+1) :
    word (k:=k) xs ∈ normalizedCobExactCoefficients21 k u n := by
  apply (Finsupp.mem_supported k _).mpr
  intro w hw
  have h : w = FreeMonoid.ofList xs := Finset.mem_singleton.mp
    (Finsupp.support_single_subset (a:=FreeMonoid.ofList xs) (b:=(1:k)) hw)
  subst w
  exact hx

theorem normalizedCobFirstSeparatorWord_exactLength21 (n : ℕ) (xs : List (CleanBlock21 u))
    (hx : normalizedCobCleanLetterLength21 u (FreeMonoid.ofList xs) = n+1) :
    normalizedCobFirstSeparatorWord21 k u xs ∈ normalizedCobExactCoefficients21 k u n := by
  cases xs with
  | nil => exact Submodule.zero_mem _
  | cons a bxs =>
    cases bxs with
    | nil => exact Submodule.zero_mem _
    | cons b xs =>
      change (if a.val.val.length = 1 then koszulSign k (normalizedCobCleanBlockDegree21 a) •
        word (normalizedCobMergeLeadingClean21 u a b::xs) else 0) ∈ _
      by_cases ha : a.val.val.length = 1
      · rw [if_pos ha]
        exact Submodule.smul_mem _ _ (normalizedCobExactCoefficients_word_mem21 u n _
          ((normalizedCobMergeLeadingClean_length21 u a b xs).trans hx))
      · rw [if_neg ha]
        exact Submodule.zero_mem _

def normalizedCobFirstSeparatorExact21 (n : ℕ) :
    normalizedCobExactCoefficients21 k u n →ₗ[k] normalizedCobExactCoefficients21 k u n :=
  ((normalizedCobFirstSeparatorCoordinates21 k u).comp
    (normalizedCobExactCoefficients21 k u n).subtype).codRestrict
    (normalizedCobExactCoefficients21 k u n) (by
      intro x
      change normalizedCobFirstSeparatorCoordinates21 k u x.val ∈ _
      apply BarTriangular.map_mem_of_single
      intro w hw
      have hh : normalizedCobCleanLetterLength21 u (FreeMonoid.ofList (FreeMonoid.toList w)) = n+1 :=
        (Finsupp.mem_supported k x.val).mp x.property w hw
      change normalizedCobFirstSeparatorCoordinates21 k u (Finsupp.single w (1:k)) ∈ _
      rw [normalizedCobFirstSeparatorCoordinates_single21,one_smul]
      exact normalizedCobFirstSeparatorWord_exactLength21 u n (FreeMonoid.toList w) hh)

theorem normalizedCobFirstSeparatorExact_read21 (n : ℕ) (x : normalizedCobExactCoefficients21 k u n) :
    (normalizedCobFirstSeparatorExact21 u n x).val = normalizedCobFirstSeparatorCoordinates21 k u x.val :=
  rfl

#print axioms normalizedCobFirstSeparatorWord_cut21
#print axioms normalizedCobFirstSeparatorCoordinates_single21
#print axioms normalizedCobFirstSeparatorWord_exactLength21
#print axioms normalizedCobFirstSeparatorExact_read21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
