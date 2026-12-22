import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarFirstSeparatorOnQ21

/-! The literal original first-separator preserves every flattened
length bound. Independent of the quotient-coordinate realization. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

private theorem firstSeparatorWord_lengthLe21 (n : ℕ) (xs : List (CleanBlock21 u))
    (hx : normalizedCobCleanLetterLength21 u (FreeMonoid.ofList xs) ≤ n) :
    normalizedCobFirstSeparatorWord21 k u xs ∈
      Finsupp.supported k k {w | normalizedCobCleanLetterLength21 u w ≤ n} := by
  cases xs with
  | nil => exact Submodule.zero_mem _
  | cons a xs =>
    let l := normalizedCobCleanLetterLength21 u (FreeMonoid.ofList (a::xs))
    have hl : 0 < l := by
      change 0 < a.val.val.length + (xs.map fun b => b.val.val.length).sum
      have ha := List.length_pos_iff.mpr a.val.property
      omega
    have he : l = (l-1)+1 := by omega
    have hh := normalizedCobFirstSeparatorWord_exactLength21 (k:=k) u (l-1) (a::xs) he
    apply (Finsupp.mem_supported k _).mpr
    intro w hw
    have hw' : normalizedCobCleanLetterLength21 u w = (l-1)+1 :=
      (Finsupp.mem_supported k _).mp hh hw
    exact (hw'.trans he.symm).le.trans hx

theorem normalizedCobFirstSeparatorOnQ_coordinates21 (x : NormalizedBlockAlgebra21 k u) :
    normalizedCobCleanWordCoordinates21 k u (normalizedCobFirstSeparatorOnQ21 k u x) =
      normalizedCobFirstSeparatorCoordinates21 k u (normalizedCobCleanWordCoordinates21 k u x) :=
  (normalizedCobCleanWordCoordinates21 k u).apply_symm_apply _

theorem normalizedCobFirstSeparatorOnQ_length21 (n : ℕ) {x : NormalizedBlockAlgebra21 k u}
    (hx : x ∈ normalizedCobLengthAtMost21 k u n) :
    normalizedCobFirstSeparatorOnQ21 k u x ∈ normalizedCobLengthAtMost21 k u n := by
  let E := normalizedCobCleanWordCoordinates21 k u
  change E (normalizedCobFirstSeparatorOnQ21 k u x) ∈
    Finsupp.supported k k {w | normalizedCobCleanLetterLength21 u w ≤ n}
  rw [normalizedCobFirstSeparatorOnQ_coordinates21]
  apply BarTriangular.map_mem_of_single
  intro w hw
  have hle : normalizedCobCleanLetterLength21 u (FreeMonoid.ofList (FreeMonoid.toList w)) ≤ n :=
    (mem_normalizedCobLengthAtMost21 u n x).mp hx w hw
  change normalizedCobFirstSeparatorCoordinates21 k u (Finsupp.single w (1:k)) ∈ _
  rw [normalizedCobFirstSeparatorCoordinates_single21,one_smul]
  exact firstSeparatorWord_lengthLe21 u n (FreeMonoid.toList w) hle

def normalizedCobFirstSeparatorLengthOn21 (n : ℕ) :
    normalizedCobLengthAtMost21 k u n →ₗ[k] normalizedCobLengthAtMost21 k u n :=
  ((normalizedCobFirstSeparatorOnQ21 k u).comp (normalizedCobLengthAtMost21 k u n).subtype).codRestrict _
    (fun x => normalizedCobFirstSeparatorOnQ_length21 u n x.property)

#print axioms normalizedCobFirstSeparatorOnQ_coordinates21
#print axioms normalizedCobFirstSeparatorOnQ_length21
#print axioms normalizedCobFirstSeparatorLengthOn21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
