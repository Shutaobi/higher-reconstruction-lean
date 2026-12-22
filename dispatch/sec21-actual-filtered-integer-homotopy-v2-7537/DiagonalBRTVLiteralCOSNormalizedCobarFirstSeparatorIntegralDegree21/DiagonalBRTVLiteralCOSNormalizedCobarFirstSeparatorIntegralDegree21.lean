import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarFirstSeparatorOnQ21

/-! The literal first-separator map on the original ordinary
normalized cobar lowers the actual integer degree by one.
Extend the same clean-word calculation over the original Finsupp
support; no filtration quotient or substitute grading is introduced. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

theorem normalizedCobFirstSeparatorWord_degree21 (xs : List (CleanBlock21 u)) (q : ℤ)
    (hx : degree (normalizedCobCleanBlockDegree21 (u:=u)) xs = q) :
    normalizedCobFirstSeparatorWord21 k u xs ∈
      BarTriangular.Homogeneous k (normalizedCobCleanBlockDegree21 (u:=u)) (q-1) := by
  cases xs with
  | nil => exact Submodule.zero_mem _
  | cons a ys =>
    cases ys with
    | nil => exact Submodule.zero_mem _
    | cons b ys =>
      by_cases ha : a.val.val.length = 1
      · rw [normalizedCobFirstSeparatorWord_cut21 u a b ys ha]
        have he := (normalizedCobMergeLeadingClean_degree21 u a b ys).trans hx
        have hd : degree (normalizedCobCleanBlockDegree21 (u:=u))
            (normalizedCobMergeLeadingClean21 u a b::ys) = q-1 := by omega
        refine (BarTriangular.Homogeneous k (normalizedCobCleanBlockDegree21 (u:=u)) (q-1)).smul_mem _ ?_
        rw [← hd]
        exact BarTriangular.word_grade (normalizedCobCleanBlockDegree21 (u:=u))
          (normalizedCobMergeLeadingClean21 u a b::ys)
      · have hz : normalizedCobFirstSeparatorWord21 k u (a::b::ys) = 0 := if_neg ha
        rw [hz]
        exact Submodule.zero_mem _

theorem normalizedCobFirstSeparatorOnQ_degree21 (q : ℤ) {x : NormalizedBlockAlgebra21 k u}
    (hx : x ∈ normalizedCobIntegralPiece21 k u q) :
    normalizedCobFirstSeparatorOnQ21 k u x ∈ normalizedCobIntegralPiece21 k u (q-1) := by
  let E := normalizedCobCleanWordCoordinates21 k u
  change E (E.symm (normalizedCobFirstSeparatorCoordinates21 k u (E x))) ∈
    BarTriangular.Homogeneous k (normalizedCobCleanBlockDegree21 (u:=u)) (q-1)
  rw [AlgEquiv.apply_symm_apply]
  apply BarTriangular.map_mem_of_single
  intro w hw
  have hd : degree (normalizedCobCleanBlockDegree21 (u:=u)) (FreeMonoid.toList w) = q :=
    (mem_normalizedCobIntegralPiece21 u q x).mp hx w hw
  change normalizedCobFirstSeparatorCoordinates21 k u (Finsupp.single w (1:k)) ∈ _
  rw [normalizedCobFirstSeparatorCoordinates_single21,one_smul]
  exact normalizedCobFirstSeparatorWord_degree21 u (FreeMonoid.toList w) q hd

def normalizedCobFirstSeparatorOnIntegralPiece21 (q : ℤ) :
    normalizedCobIntegralPiece21 k u q →ₗ[k] normalizedCobIntegralPiece21 k u (q-1) :=
  ((normalizedCobFirstSeparatorOnQ21 k u).comp (normalizedCobIntegralPiece21 k u q).subtype).codRestrict
    (normalizedCobIntegralPiece21 k u (q-1))
    (fun x => normalizedCobFirstSeparatorOnQ_degree21 u q x.property)

theorem normalizedCobFirstSeparatorOnIntegralPiece_read21 (q : ℤ) (x : normalizedCobIntegralPiece21 k u q) :
    (normalizedCobFirstSeparatorOnIntegralPiece21 u q x).val = normalizedCobFirstSeparatorOnQ21 k u x.val :=
  rfl

#print axioms normalizedCobFirstSeparatorWord_degree21
#print axioms normalizedCobFirstSeparatorOnQ_degree21
#print axioms normalizedCobFirstSeparatorOnIntegralPiece_read21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
