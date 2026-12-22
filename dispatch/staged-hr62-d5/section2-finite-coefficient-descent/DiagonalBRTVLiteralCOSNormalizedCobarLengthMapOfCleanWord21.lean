import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthFiltration21

/-! A monomial length bound extends over the actual finite support
of the original clean-coordinate equivalence. Applying it to d
requires only the explicitly stated single-word bounds, not an
assumption of preservation on arbitrary elements. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

theorem normalizedCobLengthAtMost_map_of_cleanWord21
    (F : NormalizedBlockAlgebra21 k u →ₗ[k] NormalizedBlockAlgebra21 k u) (n m : ℕ)
    (hword : ∀ bs : List (CleanBlock21 u), (bs.map fun b => b.val.val.length).sum ≤ n →
      F (normalizedCobCleanWord21 k u bs) ∈ normalizedCobLengthAtMost21 k u m) :
    normalizedCobLengthAtMost21 k u n ≤ (normalizedCobLengthAtMost21 k u m).comap F := by
  intro x hx
  let E := normalizedCobCleanWordCoordinates21 k u
  let T : Words k (CleanBlock21 u) →ₗ[k] Words k (CleanBlock21 u) :=
    E.toLinearEquiv.toLinearMap.comp (F.comp E.symm.toLinearEquiv.toLinearMap)
  let V : Submodule k (Words k (CleanBlock21 u)) :=
    Finsupp.supported k k {w : FreeMonoid (CleanBlock21 u) | normalizedCobCleanLetterLength21 u w ≤ m}
  have hT : T (E x) ∈ V := by
    apply BarTriangular.map_mem_of_single
    intro w hw
    have hl : ((FreeMonoid.toList w).map fun b => b.val.val.length).sum ≤ n :=
      (mem_normalizedCobLengthAtMost21 u n x).mp hx w hw
    have he : E.symm (MonoidAlgebra.single w (1:k)) =
        normalizedCobCleanWord21 k u (FreeMonoid.toList w) := by
      apply E.injective
      rw [AlgEquiv.apply_symm_apply]
      exact (normalizedCobCleanWordCoordinates_word21 (k:=k) u (FreeMonoid.toList w)).symm
    change E (F (E.symm (MonoidAlgebra.single w (1:k)))) ∈ V
    rw [he]
    exact hword (FreeMonoid.toList w) hl
  change E (F (E.symm (E x))) ∈ V at hT
  rw [AlgEquiv.symm_apply_apply] at hT
  exact hT

#print axioms normalizedCobLengthAtMost_map_of_cleanWord21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
